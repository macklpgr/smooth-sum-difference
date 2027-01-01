import PairBound

open Filter Finset MeasureTheory
noncomputable section
namespace Smooth

theorem range_cost {f : ℝ → ℤ} (h : FiniteLaw f) (S : Finset ℤ)
    (hs : ∀ x ∈ Set.Ico (0:ℝ) 1, f x ∈ S) (K : ℝ) (hp : 0 < K)
    (hk : (#S:ℝ) ≤ K) : shannon f ≤ Real.log K + 1 := by
  have total : ∑ i ∈ S, massAt f i = 1 := (FiniteLaw.mk S hs h.meas).total
  have aux (i) : massAt f i * (-Real.log (massAt f i)) ≤
      massAt f i * Real.log K + 1/K := by
    rcases (mass_bounds f i).1.eq_or_lt with he | he
    · simp only [← he,zero_mul, zero_add]
      positivity
    have hh := Real.log_le_sub_one_of_pos (div_pos (div_pos one_pos hp) he)
    rw [Real.log_div (by positivity) he.ne', one_div, Real.log_inv] at hh
    have ht := mul_le_mul_of_nonneg_left hh he.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ he.ne'] at ht
    rw [one_div]
    linarith
  rw [shannon_sum hs]
  refine (sum_le_sum (fun i _ => aux i)).trans ?_
  rw [sum_add_distrib, ← sum_mul, total, one_mul, sum_const, nsmul_eq_mul,
    ← mul_div_assoc, mul_one]
  exact add_le_add le_rfl ((div_le_one hp).mpr hk)

theorem bounded_projection {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc 0 1))
    (t : ℝ) : ∃ C : ℝ, ∀ n, shannon (realBin F t n) ≤ (n:ℝ)*Real.log 2 + C := by
  have hc : ContinuousOn (fun x => |F x + t*x|) (Set.Icc 0 1) :=
    (hF.add (continuousOn_const.mul continuousOn_id)).abs
  obtain ⟨b,hb⟩ := isCompact_Icc.bddAbove_image hc
  obtain ⟨m,hm⟩ := exists_nat_gt b
  refine ⟨Real.log (2*(m:ℝ)+1) + 1, fun n => ?_⟩
  let M := m * 2^n
  let S := Icc (-(M:ℤ)) (M:ℤ)
  have he : (M:ℝ) = (2:ℝ)^n * m := by simp [M, mul_comm]
  have hs (x) (hx : x ∈ Set.Ico (0:ℝ) 1) : realBin F t n x ∈ S := by
    have ha : |F x + t*x| ≤ m := (hb ⟨x, Set.Ico_subset_Icc_self hx, rfl⟩).trans hm.le
    have hw : |(2:ℝ)^n*(F x + t*x)| ≤ M := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^n),he]
      exact mul_le_mul_of_nonneg_left ha (by positivity)
    have lo := Int.floor_mono (abs_le.mp hw).1
    have hi := Int.floor_mono (abs_le.mp hw).2
    rw [← Int.cast_natCast (R := ℝ) M, ← Int.cast_neg, Int.floor_intCast] at lo
    rw [Int.floor_natCast] at hi
    exact mem_Icc.mpr ⟨lo,hi⟩
  have hk : (#S:ℝ) ≤ (2:ℝ)^n * (2*(m:ℝ)+1) := by
    have hcard : #S = 2*M+1 := by
      unfold S
      rw [Int.card_Icc]
      omega
    rw [hcard]
    push_cast
    rw [he]
    linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := n)]
  obtain ⟨h⟩ := law_bin hF t n
  refine (range_cost h S hs _ (by positivity) hk).trans_eq ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, add_assoc]

theorem rate_ceiling (T : Finset ℚ) (hT : T.Nonempty) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc 0 1)) {a : ℝ} (ha : 1 < a) :
    ∀ᶠ n in atTop, rationalRate T hT F n ≤ a := by
  simp only [rationalRate, sup'_le_iff, eventually_all_finset]
  intro t _
  obtain ⟨C,hC⟩ := bounded_projection hF t
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hp := mul_pos (sub_pos.mpr ha) h2
  filter_upwards [eventually_ge_atTop 1, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (C / ((a-1)*Real.log 2)))] with n hn hc
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  rw [div_le_iff₀ (mul_pos hn' h2)]
  linarith only [hC n, (div_le_iff₀ hp).mp hc]

theorem half_le_upper {T : Finset ℚ} (hT : T.Nonempty) {t u : ℚ}
    (ht : t ∈ T) (hu : u ∈ T) (hlt : u < t)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc 0 1)) :
    1/2 ≤ rationalUpper T hT F := by
  refine le_limsup_of_le (isBoundedUnder_of_eventually_le
    (rate_ceiling T hT hF (by norm_num : (1:ℝ) < 2))) ?_
  intro b hb
  by_contra! h
  obtain ⟨q,hq,hq'⟩ := exists_between h
  obtain ⟨_,hl,hr⟩ := ((eventual_half hT ht hu hlt hF hq').and hb).exists
  exact hq.not_ge (hl.trans hr)

#print axioms rate_ceiling
#print axioms half_le_upper
end Smooth
