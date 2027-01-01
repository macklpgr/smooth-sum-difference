import DimensionBounds

open Filter Finset
noncomputable section
namespace Smooth

theorem half_le_d {T : Finset ℚ} {t u : ℚ} (ht : t ∈ T) (hu : u ∈ T)
    (hlt : u < t) : 1/2 ≤ rationalD T := by
  obtain ⟨_,hF,_,_,_,hb⟩ := relaxed_rational T ⟨t,ht⟩ id
    (fun _ _ _ _ h => h) tendsto_id
  exact (half_le_upper ⟨t,ht⟩ ht hu hlt hF).trans hb

theorem upper_le_one {T : Finset ℚ} (hT : T.Nonempty) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc 0 1)) :
    rationalUpper T hT F ≤ 1 := by
  have hn (n) : 0 ≤ rationalRate T hT F n := by
    obtain ⟨t,ht⟩ := hT
    refine le_trans ?_ (le_sup' (s := T)
      (fun t => shannon (realBin F t n) / ((n:ℝ) * Real.log 2)) ht)
    refine div_nonneg (tsum_nonneg ?_) (by positivity)
    intro z
    have hz := mass_bounds (realBin F t n) z
    exact mul_nonneg hz.1 (neg_nonneg.mpr (Real.log_nonpos hz.1 hz.2))
  apply le_of_forall_gt
  intro r hr
  obtain ⟨q,hq,hqr⟩ := exists_between hr
  exact lt_of_le_of_lt (limsup_le_of_le (isCoboundedUnder_le_of_eventually_le (atTop : Filter ℕ)
    (Eventually.of_forall hn)) (rate_ceiling T hT hF hq)) hqr

def criticalValues (T : Finset ℚ) (hT : T.Nonempty) : Set ℝ :=
  {a | ∃ F, ContinuousOn F (Set.Icc 0 1) ∧ Modulus F (fun _ => 1) ∧
    a = rationalUpper T hT F}

theorem critical_infimum_bounds {T : Finset ℚ} (hT : T.Nonempty) {t u : ℚ}
    (ht : t ∈ T) (hu : u ∈ T) (hlt : u < t) :
    1/2 ≤ sInf (criticalValues T hT) ∧ sInf (criticalValues T hT) ≤ rationalD T := by
  have lo : ∀ a ∈ criticalValues T hT, 1/2 ≤ a := by
    rintro _ ⟨F,hF,_,rfl⟩
    exact half_le_upper hT ht hu hlt hF
  have near (r : ℝ) (hr : rationalD T < r) : ∃ a ∈ criticalValues T hT, a < r := by
    obtain ⟨F,hF,_,_,hm,hb⟩ := critical_rational T hT _ (sub_pos.mpr hr)
    exact ⟨_,⟨F,hF,hm,rfl⟩,by linarith⟩
  constructor
  · obtain ⟨a,ha,_⟩ := near (rationalD T + 1) (lt_add_one _)
    exact le_csInf ⟨a,ha⟩ lo
  · apply le_of_forall_gt
    intro r hr
    obtain ⟨a,ha,har⟩ := near r hr
    exact lt_of_le_of_lt (csInf_le ⟨1/2,lo⟩ ha) har

#print axioms upper_le_one
#print axioms half_le_d
#print axioms critical_infimum_bounds
end Smooth
