import Digits
import Mathlib.Data.Rat.Cast.Order

open Finset
noncomputable section
namespace Smooth

def rationalOutputs (s : Finset (ℝ × ℝ)) (t : ℚ) :=
  s.image fun p => p.2 + (t:ℝ) * p.1

def rationalMax (T : Finset ℚ) (s : Finset (ℝ × ℝ)) :=
  T.sup fun t => #(rationalOutputs s t)

def rationalRatios (T : Finset ℚ) : Set ℝ :=
  {z | ∃ s : Finset (ℝ × ℝ), 1 < D s ∧ z = Real.log (rationalMax T s) / Real.log (D s)}

def rationalD (T : Finset ℚ) := sInf (rationalRatios T)

theorem denominator (T : Finset ℚ) :
    ∃ (m : ℕ) (u : ℚ → ℤ), 0 < m ∧ ∀ t ∈ T, (u t : ℝ) = m * (t:ℝ) := by
  let m := ∏ t ∈ T, t.den
  have hm : 0 < m := prod_pos fun t _ => t.den_pos
  refine ⟨m, fun t => ((m / t.den : ℕ) : ℤ) * t.num, hm, ?_⟩
  intro t ht
  have hd : t.den ∣ m := dvd_prod_of_mem Rat.den ht
  have he : (↑(m / t.den : ℕ) : ℝ) * t.den = m := by
    exact_mod_cast Nat.div_mul_cancel hd
  have hp : (0:ℝ) < t.den := by exact_mod_cast t.den_pos
  rw [Rat.cast_def, Int.cast_mul, Int.cast_natCast]
  field_simp
  nlinarith only [congrArg (fun x : ℝ => x * t.num) he]

def scaleY (c : ℝ) (s : Finset (ℝ × ℝ)) := s.image (fun p => (p.1,c*p.2))

theorem scale_D (c : ℝ) (s : Finset (ℝ × ℝ)) : D (scaleY c s) = D s := by
  simp [D, scaleY, image_image, Function.comp_def]

theorem scale_M (T : Finset ℚ) (m : ℕ) (u : ℚ → ℤ)
    (hm : 0 < m) (hu : ∀ t ∈ T, (u t : ℝ) = m * (t:ℝ)) (s : Finset (ℝ × ℝ)) :
    M (T.image u) (scaleY m s) = rationalMax T s := by
  have hp : (m:ℝ) ≠ 0 := by positivity
  have eq (t) (ht : t ∈ T) : #(output (scaleY m s) (u t)) = #(rationalOutputs s t) := by
    have hh : output (scaleY m s) (u t) =
        (rationalOutputs s t).image (fun z => (m:ℝ)*z) := by
      simp only [output, scaleY, rationalOutputs, image_image, Function.comp_def, hu t ht]
      apply image_congr
      intro p _
      ring
    rw [hh, card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ hp h)]
  unfold M rationalMax
  apply le_antisymm
  · apply Finset.sup_le
    intro v hv
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
    rw [eq t ht]
    exact le_sup (f := fun t => #(rationalOutputs s t)) ht
  · apply Finset.sup_le
    intro t ht
    rw [← eq t ht]
    exact le_sup (f := fun v => #(output (scaleY m s) v)) (mem_image_of_mem u ht)

theorem scale_d (T : Finset ℚ) (m : ℕ) (u : ℚ → ℤ)
    (hm : 0 < m) (hu : ∀ t ∈ T, (u t : ℝ) = m * (t:ℝ)) :
    d (T.image u) = rationalD T := by
  unfold d rationalD
  apply congrArg sInf
  ext z
  constructor
  · rintro ⟨s,hs,rfl⟩
    have hp : (m:ℝ) ≠ 0 := by positivity
    have he : scaleY m (scaleY (m:ℝ)⁻¹ s) = s := by
      simp [scaleY, image_image, Function.comp_def, hp]
    refine ⟨scaleY (m:ℝ)⁻¹ s, by rwa [scale_D], ?_⟩
    rw [scale_D, ← scale_M T m u hm hu, he]
  · rintro ⟨s,hs,rfl⟩
    exact ⟨scaleY m s, by rwa [scale_D], by rw [scale_D, scale_M T m u hm hu]⟩

#print axioms denominator
#print axioms scale_d
end Smooth
