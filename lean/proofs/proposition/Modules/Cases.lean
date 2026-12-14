import ScaledRow

namespace BinomialNondivisibility

def Witness (p a b : ℕ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ¬ (p*n-1) ∣ (a*n).choose (b*n)

private theorem scaled_finish {p a b q s : ℕ} (hp : 0 < p) (ha : 0 < a) (hba : b ≤ a)
    (hq : q.Prime) (hqa : ¬ q ∣ a) (hs : 0 < s) (hsq : s < q) (has : q ∣ a+p*s)
    (hsmall : ∀ n, q ∣ p*n-1 → b*n%q ≤ q-s) :
    Witness p a b := by
  obtain ⟨n,hn,hqmod,hqchoose⟩ := scaled_row hp ha hba hq hqa hs hsq has hsmall
  exact ⟨n,hn,fun h => hqchoose (hqmod.trans h)⟩

theorem not_dvd_top {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hba : b ≤ a)
    (hpa : ¬ p ∣ a) : Witness p a b := by
  obtain ⟨q,hq,hqsum⟩ := Nat.exists_prime_and_dvd (show a+p ≠ 1 by have := hp.two_le; omega)
  have hqa : ¬ q ∣ a := by
    intro ha'
    have hqp : q ∣ p := by simpa using Nat.dvd_sub hqsum ha'
    have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    exact hpa (he ▸ ha')
  refine scaled_finish hp.pos ha hba hq hqa (by decide) hq.one_lt ?_ ?_
  · simpa using hqsum
  · intro n _
    exact Nat.le_pred_of_lt (Nat.mod_lt _ hq.pos)

private theorem unit_shift {p A q : ℕ} (hq : q.Prime) (hA : ¬ q ∣ A) :
    0 < q-A%q ∧ q-A%q < q ∧ q ∣ p*A+p*(q-A%q) := by
  have hnon : 0 < A%q := Nat.pos_of_ne_zero (mt Nat.dvd_iff_mod_eq_zero.mpr hA)
  have hlt := Nat.mod_lt A hq.pos
  refine ⟨by omega,by omega,?_⟩
  have he : A+(q-A%q) = q*(A/q+1) := by
    have hh := Nat.mod_add_div A q
    rw [Nat.mul_add,Nat.mul_one]
    omega
  rw [← Nat.mul_add,he]
  exact dvd_mul_of_dvd_right (dvd_mul_right q _) p

theorem common_multiple {p A B : ℕ} (hp : 0 < p) (hA : 0 < A) (hBA : B ≤ A) :
    Witness p (p*A) (p*B) := by
  have ha : 0 < p*A := Nat.mul_pos hp hA
  obtain ⟨q,hqgt,hq⟩ := Nat.exists_infinite_primes (p*A+1)
  have hAq : A < q := by have := Nat.le_mul_of_pos_left A hp; omega
  have hqA : ¬ q ∣ A := fun h => (Nat.not_lt_of_ge (Nat.le_of_dvd hA h)) hAq
  have hqa : ¬ q ∣ p*A := fun h => (Nat.not_lt_of_ge (Nat.le_of_dvd ha h)) (by omega)
  obtain ⟨hs,hsq,hdiv⟩ := unit_shift (p := p) hq hqA
  apply scaled_finish hp ha (Nat.mul_le_mul_left _ hBA) hq hqa hs hsq hdiv
  intro n hn
  by_cases hn0 : n = 0
  · simp [hn0]
  have hnmod : p*n ≡ 1 [MOD q] :=
    (Nat.modEq_iff_dvd' (Nat.mul_pos hp (Nat.pos_of_ne_zero hn0))).mpr hn |>.symm
  have hBq : B < q := hBA.trans_lt hAq
  change (p*B*n)%q ≤ q-(q-A%q)
  have hres : (p*B*n)%q = B := by
    have h := hnmod.mul_left B
    simpa only [Nat.ModEq,mul_one,Nat.mod_eq_of_lt hBq,
      show B*(p*n) = p*B*n by ring] using h
  rw [hres,Nat.mod_eq_of_lt hAq]
  omega

private theorem cancel_power_valuation {q a b : ℕ} (hq : q.Prime)
    (ha : 0 < a) (hb : 0 < b) (hval : a.factorization q < b.factorization q) :
    ∃ e A B, a = q^e*A ∧ b = q^e*B ∧ ¬ q ∣ A ∧ q ∣ B := by
  let e := a.factorization q
  obtain ⟨A,hA⟩ := (hq.pow_dvd_iff_le_factorization ha.ne').mpr (le_refl e)
  obtain ⟨B,hB⟩ := (hq.pow_dvd_iff_le_factorization hb.ne').mpr (show e ≤ b.factorization q from hval.le)
  refine ⟨e,A,B,hA,hB,?_,?_⟩
  · rintro ⟨C,hC⟩
    have h : q^(e+1) ∣ a := ⟨C,by rw [hA,hC,pow_succ,mul_assoc]⟩
    have hh := (hq.pow_dvd_iff_le_factorization ha.ne').mp h
    exact (Nat.not_succ_le_self e) hh
  · obtain ⟨C,hC⟩ := (hq.pow_dvd_iff_le_factorization hb.ne').mpr (Nat.succ_le_of_lt hval)
    refine ⟨C,?_⟩
    have he : q^e*B = q^e*(q*C) := by rw [← hB,hC,pow_succ,mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hq.pos) he

theorem higher_bottom_valuation {p a b q : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hb : 0 < b) (hba : b ≤ a) (hpa : p ∣ a) (hq : q.Prime) (hqp : q ≠ p)
    (hval : a.factorization q < b.factorization q) : Witness p a b := by
  obtain ⟨e,A,B,hA,hB,hqA,hqB⟩ := cancel_power_valuation hq ha hb hval
  have hpos : 0 < A := by
    have hmul : 0 < q^e*A := hA ▸ ha
    exact Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hmul)
  have hB' : B ≤ A := Nat.le_of_mul_le_mul_left (hB ▸ hA ▸ hba) (Nat.pow_pos hq.pos)
  have hpA : p ∣ A := by
    have hh := hp.dvd_mul.mp (hA ▸ hpa)
    exact hh.resolve_left (fun h => hqp (((Nat.prime_dvd_prime_iff_eq hp hq).mp
      (hp.dvd_of_dvd_pow h)).symm))
  obtain ⟨C,hC⟩ := hpA
  have hqC : ¬ q ∣ C := fun h => hqA (hC ▸ dvd_mul_of_dvd_right h p)
  obtain ⟨hs,hsq,hdiv⟩ := unit_shift (p := p) hq hqC
  have hsums : q ∣ A+p*(q-C%q) := hC ▸ hdiv
  obtain ⟨n,hn,hd,hchoose⟩ := scaled_row hp.pos hpos hB' hq hqA hs hsq hsums
    (fun n _ => by simp [Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left hqB n)])
  refine ⟨n,hn,?_⟩
  intro h
  have hqC' := hd.trans h
  have hq' : q ∣ (q^e*(A*n)).choose (q^e*(B*n)) := by
    simpa only [hA,hB,mul_assoc] using hqC'
  have : Fact q.Prime := ⟨hq⟩
  apply hchoose
  rw [Nat.dvd_iff_mod_eq_zero] at hq' ⊢
  have hc := Choose.choose_pow_mul_pow_mul_modEq_choose_nat
    (p := q) (a := A*n) (b := B*n) (k := e)
  rw [Nat.ModEq] at hc
  exact hc.symm.trans hq'

end BinomialNondivisibility
