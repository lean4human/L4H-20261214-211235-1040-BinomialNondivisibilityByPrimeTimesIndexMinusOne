import Mathlib

namespace BinomialNondivisibility

private theorem no_dvd_of_digits {q a b : ℕ} (hq : q.Prime)
    (hl : b%q ≤ a%q) (hh : ¬ q ∣ (a/q).choose (b/q)) :
    ¬ q ∣ a.choose b := by
  let : Fact q.Prime := ⟨hq⟩
  have digit := hq.coprime_iff_not_dvd.mp (hq.coprime_choose_of_lt (Nat.mod_lt a hq.pos) hl)
  rw [Nat.dvd_iff_mod_eq_zero,
    Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := q),
    ← Nat.dvd_iff_mod_eq_zero, hq.dvd_mul]
  exact not_or.mpr ⟨digit,hh⟩

private theorem filled_row {q s : ℕ} (hq : q.Prime) (hs : 0 < s) (hsq : s < q)
    (k : ℕ) {b : ℕ} (hb : b ≤ s*q^k-1) :
    ¬ q ∣ (s*q^k-1).choose b := by
  induction k generalizing b with
  | zero =>
    simp only [pow_zero,mul_one] at hb ⊢
    exact hq.coprime_iff_not_dvd.mp (hq.coprime_choose_of_lt (by omega) hb)
  | succ k ih =>
    have hpos : 0 < s*q^k := Nat.mul_pos hs (pow_pos hq.pos _)
    have he : s*q^(k+1)-1 = (q-1)+q*(s*q^k-1) := by
      rw [pow_succ,← mul_assoc,mul_comm (s*q^k) q,Nat.mul_sub_left_distrib,mul_one]
      have := Nat.le_mul_of_pos_right q hpos
      omega
    have hmod : (s*q^(k+1)-1)%q = q-1 := by
      rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    have hdiv : (s*q^(k+1)-1)/q = s*q^k-1 := by
      rw [he,Nat.add_mul_div_left _ _ hq.pos,Nat.div_eq_of_lt (by omega),zero_add]
    refine no_dvd_of_digits hq (hmod ▸ Nat.le_pred_of_lt (Nat.mod_lt b hq.pos)) ?_
    have h := Nat.div_le_div_right (c := q) hb
    rw [hdiv] at h ⊢
    exact ih h

private theorem scaled_value_digits {q s k : ℕ} (hq : q.Prime) (hs : 0 < s) (hsq : s < q)
    {t : ℕ} (he : t = s * (q^(k+1)-1)) :
    t%q = q-s ∧ t/q = s*q^k-1 := by
  have hpos : 0 < s*q^k := Nat.mul_pos hs (pow_pos hq.pos _)
  have hs' : s ≤ q := hsq.le
  have hq' : q ≤ q*(s*q^k) := Nat.le_mul_of_pos_right q hpos
  have ht : t = (q-s)+q*(s*q^k-1) := by
    rw [he,Nat.mul_sub_left_distrib,pow_succ,mul_one,← mul_assoc,mul_comm (s*q^k) q,
      Nat.mul_sub_left_distrib,mul_one]
    omega
  have hl : q-s < q := by omega
  constructor
  · rw [ht,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl]
  · rw [ht,Nat.add_mul_div_left _ _ hq.pos,Nat.div_eq_of_lt hl,zero_add]

theorem scaled_row {p a b q s : ℕ} (hp : 0 < p) (ha : 0 < a) (hba : b ≤ a)
    (hq : q.Prime) (hqa : ¬ q ∣ a) (hs : 0 < s) (hsq : s < q) (has : q ∣ a+p*s)
    (hsmall : ∀ n, q ∣ p*n-1 → b*n%q ≤ q-s) :
    ∃ n : ℕ, 0 < n ∧ q ∣ p*n-1 ∧ ¬ q ∣ (a*n).choose (b*n) := by
  let : Fact q.Prime := ⟨hq⟩
  let exponent := a.totient
  have hpos : 0 < exponent := Nat.totient_pos.mpr ha
  have hk : 1 < q^exponent := Nat.one_lt_pow hpos.ne' hq.one_lt
  have hc : q.Coprime a := hq.coprime_iff_not_dvd.mpr hqa
  have he : a ∣ q^exponent-1 := (Nat.ModEq.pow_totient hc).symm.dvd'
  obtain ⟨t,ht⟩ := he
  have htpos : 0 < t := by
    by_contra! ht0
    simp [Nat.eq_zero_of_le_zero ht0] at ht
    omega
  let n := s*t
  have hn : 0 < n := Nat.mul_pos hs htpos
  have han : a*n = s*(q^exponent-1) := by rw [ht]; dsimp [n]; ring
  have hpq : (q:ZMod q) = 0 := ZMod.natCast_self _
  have hpow : (q^exponent : ℕ) % q = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self _ hpos.ne')
  have hz : ((q^exponent : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
    (Nat.dvd_iff_mod_eq_zero.mpr hpow)
  have hz' : (a : ZMod q)*n = -(s : ZMod q) := by
    exact_mod_cast (show ((a*n : ℕ) : ZMod q) = -(s : ZMod q) by
      rw [han,Nat.cast_mul,Nat.cast_sub hk.le,Nat.cast_one,hz]
      ring)
  have hzsum : (a : ZMod q) + p*s = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr has
  have ha' : (a : ZMod q) ≠ 0 := fun h => hqa ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have h1 : 1 ≤ p*n := Nat.mul_pos hp hn
  have hm : q ∣ p*n-1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have heq : (a : ZMod q) * ((p*n-1 : ℕ) : ZMod q) = 0 := by
      push_cast [Nat.cast_sub h1]
      calc
        _ = p*((a : ZMod q)*n)-a := by ring
        _ = -((a : ZMod q)+p*s) := by rw [hz']; ring
        _ = 0 := by rw [hzsum,neg_zero]
    exact (mul_eq_zero.mp heq).resolve_left ha'
  obtain ⟨k,hk'⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [hk'] at han
  obtain ⟨hmod,hdiv⟩ := scaled_value_digits hq hs hsq han
  refine ⟨n,hn,hm,no_dvd_of_digits hq (hmod ▸ hsmall n hm) ?_⟩
  have hndiv := Nat.div_le_div_right (c := q) (Nat.mul_le_mul_right n hba)
  rw [hdiv] at hndiv ⊢
  exact filled_row hq hs hsq k hndiv

end BinomialNondivisibility
