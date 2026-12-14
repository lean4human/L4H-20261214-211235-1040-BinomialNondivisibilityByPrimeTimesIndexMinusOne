import Cases

namespace BinomialNondivisibility

private theorem twice_le_of_proper_dvd {d a : ℕ} (hlt : d < a) (hd : d ∣ a) :
    2*d ≤ a := by
  obtain ⟨k,hk⟩ := hd
  have hk' : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all
  rw [hk, Nat.mul_comm 2 d]
  exact Nat.mul_le_mul_left d hk'

private theorem witness_of_nondivisor {p a b : ℕ} (hp : p.Prime) (hb : 0 < b)
    (hba : b ≤ a) (hpa : p ∣ a) (hpb : ¬ p ∣ b) (hd : ¬ b ∣ a) :
    Witness p a b := by
  have ha : 0 < a := hb.trans_le hba
  have hval : ¬ b.factorization ≤ a.factorization :=
    fun h => hd ((Nat.factorization_le_iff_dvd hb.ne' ha.ne').mp h)
  rw [Finsupp.le_def] at hval
  push Not at hval
  obtain ⟨q,hq⟩ := hval
  have hqpos : 0 < b.factorization q := Nat.zero_lt_of_lt hq
  have hqp : q.Prime := by
    by_contra h
    exact hqpos.ne' (Nat.factorization_eq_zero_of_not_prime _ h)
  have hpq : q ≠ p := by
    intro he
    subst q
    exact hpb ((hp.dvd_iff_one_le_factorization hb.ne').mpr hqpos)
  exact higher_bottom_valuation hp ha hb hba hpa hqp hpq hq

theorem guo_krattenthaler (p a b : ℕ) (hp : p.Prime) (ho : Odd p)
    (hb : 0 < b) (hba : b < a) : Witness p a b := by
  have ha : 0 < a := hb.trans hba
  by_cases hpa : p ∣ a
  · by_cases hpb : p ∣ b
    · obtain ⟨A,rfl⟩ := hpa
      obtain ⟨B,rfl⟩ := hpb
      exact common_multiple hp.pos (Nat.pos_of_mul_pos_left ha)
        (Nat.le_of_mul_le_mul_left hba.le hp.pos)
    · have hc : 0 < a-b := Nat.sub_pos_of_lt hba
      have hpc : ¬ p ∣ a-b := by
        intro h
        have he : p ∣ (a-b)+b := by rwa [Nat.sub_add_cancel hba.le]
        have h' := Nat.dvd_sub he h
        exact hpb (by simpa using h')
      by_cases hd : b ∣ a
      · have he : ¬ (a-b) ∣ a := by
          intro hcdiv
          have hb2 := twice_le_of_proper_dvd hba hd
          have hc2 := twice_le_of_proper_dvd (by omega : a-b<a) hcdiv
          have heq : a = b*2 := by omega
          rw [heq] at hpa
          have hp2 : ¬ p ∣ 2 := by
            intro h
            have h' := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
            rw [h'] at ho
            exact (by decide : ¬ Odd (2 : ℕ)) ho
          exact (hp.dvd_mul.mp hpa).elim hpb hp2
        obtain ⟨n,hn,hnd⟩ := witness_of_nondivisor hp hc (by omega) hpa hpc he
        refine ⟨n,hn,?_⟩
        have hnle := Nat.mul_le_mul_right n hba.le
        simpa only [Nat.sub_mul, Nat.choose_symm hnle] using hnd
      · exact witness_of_nondivisor hp hb hba.le hpa hpb hd
  · exact not_dvd_top hp ha hba.le hpa

end BinomialNondivisibility
