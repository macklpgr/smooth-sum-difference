import Construction
import Coarsening
import RationalSlopes

open Finset Filter
noncomputable section
namespace Smooth

def rationalRate (T : Finset ℚ) (hT : T.Nonempty) (F : ℝ → ℝ) (n : ℕ) :=
  T.sup' hT fun t => shannon (realBin F t n) / ((n:ℝ) * Real.log 2)

def rationalUpper (T : Finset ℚ) (hT : T.Nonempty) (F : ℝ → ℝ) :=
  limsup (rationalRate T hT F) atTop

theorem divide_modulus {F L : ℝ → ℝ} (h : Modulus F L) (m : ℕ) (hm : 0 < m) :
    Modulus (fun x => F x / m) L := by
  obtain ⟨C,hC,δ,hδ,h⟩ := h
  refine ⟨C/m, by positivity, δ,hδ, ?_⟩
  intro r hr hr' x hx y hy hxy
  have hp : 0 < (m:ℝ) := by positivity
  rw [← sub_div, abs_div, abs_of_pos hp]
  exact (div_le_div_of_nonneg_right (h r hr hr' x hx y hy hxy) hp.le).trans_eq (by ring)

theorem rational_transfer (T : Finset ℚ) (hT : T.Nonempty)
    (m : ℕ) (u : ℚ → ℤ) (hm : 0 < m) (hu : ∀ t ∈ T, (u t : ℝ) = m * (t:ℝ))
    {F L : ℝ → ℝ} {a : ℝ} (hF : ContinuousOn F (Set.Icc 0 1)) (h0 : F 0 = 0)
    (h1 : F 1 = 0) (hL : Modulus F L)
    (hc : Controlled (T.image u) (image_nonempty.mpr hT) F a) :
    ∃ G : ℝ → ℝ, ContinuousOn G (Set.Icc 0 1) ∧ G 0 = 0 ∧ G 1 = 0 ∧
      Modulus G L ∧ rationalUpper T hT G ≤ a := by
  let G := fun x => F x / m
  refine ⟨G, hF.div_const _, by simp [G,h0], by simp [G,h1], divide_modulus hL m hm, ?_⟩
  have nn (n) : 0 ≤ rationalRate T hT G n := by
    obtain ⟨t,ht⟩ := hT
    refine le_trans ?_ (le_sup' (s := T)
      (fun t => shannon (realBin G t n) / ((n:ℝ) * Real.log 2)) ht)
    refine div_nonneg (tsum_nonneg ?_) (by positivity)
    intro z
    have hz := mass_bounds (realBin G t n) z
    exact mul_nonneg hz.1 (neg_nonneg.mpr (Real.log_nonpos hz.1 hz.2))
  apply le_of_forall_gt
  intro r hr
  obtain ⟨q,hq,hqr⟩ := exists_between hr
  refine lt_of_le_of_lt (limsup_le_of_le (isCoboundedUnder_le_of_eventually_le
    (atTop : Filter ℕ) (Eventually.of_forall nn)) ?_) hqr
  filter_upwards [hc q hq] with n hn
  rw [rate, sup'_le_iff] at hn
  rw [rationalRate, sup'_le_iff]
  intro t ht
  exact (div_le_div_of_nonneg_right (divide_entropy hF m hm (u t) t (hu t ht) n)
    (by positivity : 0 ≤ (n:ℝ) * Real.log 2)).trans (hn _ (mem_image_of_mem u ht))

/-- The relaxed upper bound at the finite exponent for rational slopes. -/
theorem relaxed_rational (T : Finset ℚ) (hT : T.Nonempty) (L : ℝ → ℝ)
    (hm : MonotoneOn L (Set.Ici 1)) (hl : Tendsto L atTop atTop) :
    ∃ F : ℝ → ℝ, ContinuousOn F (Set.Icc 0 1) ∧ F 0 = 0 ∧ F 1 = 0 ∧
      Modulus F L ∧ rationalUpper T hT F ≤ rationalD T := by
  obtain ⟨m,u,hp,hu⟩ := denominator T
  obtain ⟨F,hF,h0,h1,hL,_,hc⟩ := relaxed_construction (T.image u)
    (image_nonempty.mpr hT) L hm hl
  rw [scale_d T m u hp hu] at hc
  exact rational_transfer T hT m u hp hu hF h0 h1 hL hc

/-- At critical regularity one can approach the finite exponent from above. -/
theorem critical_rational (T : Finset ℚ) (hT : T.Nonempty) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : ℝ → ℝ, ContinuousOn F (Set.Icc 0 1) ∧ F 0 = 0 ∧ F 1 = 0 ∧
      Modulus F (fun _ => 1) ∧ rationalUpper T hT F < rationalD T + ε := by
  obtain ⟨m,u,hp,hu⟩ := denominator T
  obtain ⟨F,hF,h0,h1,hL,_,a,ha,hc⟩ := critical_construction (T.image u)
    (image_nonempty.mpr hT) ε hε
  obtain ⟨G,hG,hz,ho,hM,hb⟩ := rational_transfer T hT m u hp hu hF h0 h1 hL hc
  rw [scale_d T m u hp hu] at ha
  exact ⟨G,hG,hz,ho,hM,hb.trans_lt ha⟩

#print axioms relaxed_rational
#print axioms critical_rational
end Smooth
