import BinCoding
import Mathlib.Topology.Order.Compact

open Finset MeasureTheory
noncomputable section
namespace Smooth

def atom (f : ℝ → ℤ) (z : ℤ) := Set.Ico (0:ℝ) 1 ∩ f ⁻¹' {z}

theorem shannon_sum {f : ℝ → ℤ} {D : Finset ℤ}
    (hd : ∀ x ∈ Set.Ico (0:ℝ) 1, f x ∈ D) :
    shannon f = ∑ z ∈ D, massAt f z * (-Real.log (massAt f z)) := by
  apply tsum_eq_sum
  intro z hz
  have he : atom f z = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    exact hz ((show f x = z from hx.2) ▸ hd x hx.1)
  have hh : massAt f z = 0 := by
    change volume.real (atom f z) = _
    rw [he, measureReal_empty]
  rw [hh, zero_mul]

theorem coarsen (f : ℝ → ℤ) (g : ℤ → ℤ) (D : Finset ℤ)
    (hm : ∀ z, MeasurableSet (atom f z)) (hd : ∀ x ∈ Set.Ico (0:ℝ) 1, f x ∈ D) :
    shannon (g ∘ f) ≤ shannon f := by
  have maps : ∀ i ∈ D, g i ∈ D.image g := fun _ hi => mem_image_of_mem g hi
  rw [shannon_sum (f := g ∘ f) (D := D.image g) (fun x hx => maps _ (hd x hx)), shannon_sum hd,
    ← sum_fiberwise_of_maps_to maps]
  apply sum_le_sum
  intro z _
  let S := D.filter (fun y => g y = z)
  have eq : atom (g ∘ f) z = ⋃ y ∈ S, atom f y := by
    ext x
    constructor
    · intro hx
      exact Set.mem_iUnion₂.mpr ⟨f x, mem_filter.mpr ⟨hd x hx.1,hx.2⟩,hx.1,rfl⟩
    · intro hx
      obtain ⟨y,hy,hx⟩ := Set.mem_iUnion₂.mp hx
      exact ⟨hx.1, (congrArg g (show f x = y from hx.2)).trans (mem_filter.mp hy).2⟩
  have disj : Set.PairwiseDisjoint (↑S) (atom f) := by
    intro a _ b _ hab
    exact Set.disjoint_left.mpr fun x ha hb => hab ((show f x = a from ha.2).symm.trans hb.2)
  have fin (y) : volume (atom f y) ≠ ⊤ := by
    exact ne_top_of_le_ne_top (show volume (Set.Ico (0:ℝ) 1) ≠ ⊤ by finiteness)
      (measure_mono Set.inter_subset_left)
  have sum : massAt (g ∘ f) z = ∑ y ∈ S, massAt f y := by
    change volume.real (atom (g ∘ f) z) = _
    rw [eq, measureReal_biUnion_finset disj (fun y _ => hm y) (fun y _ => fin y)]
    rfl
  conv_lhs => lhs; rw [sum]
  rw [sum_mul]
  apply sum_le_sum
  intro y hy
  rcases (mass_bounds f y).1.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  have le : massAt f y ≤ massAt (g ∘ f) z := by
    rw [sum]
    exact single_le_sum (fun i _ => (mass_bounds f i).1) hy
  exact mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log h le)) h.le

theorem bin_range {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc 0 1))
    (t : ℤ) (n : ℕ) : ∃ D : Finset ℤ, ∀ x ∈ Set.Ico (0:ℝ) 1, bin F t n x ∈ D := by
  have hc : ContinuousOn (fun x => (2:ℝ)^n * (F x + t*x)) (Set.Icc 0 1) :=
    continuousOn_const.mul (hF.add (continuousOn_const.mul continuousOn_id))
  obtain ⟨a,ha⟩ := isCompact_Icc.bddBelow_image hc
  obtain ⟨b,hb⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨Icc ⌊a⌋ ⌊b⌋, fun x hx => ?_⟩
  have hx' := Set.Ico_subset_Icc_self hx
  exact mem_Icc.mpr ⟨Int.floor_mono (ha ⟨x,hx',rfl⟩), Int.floor_mono (hb ⟨x,hx',rfl⟩)⟩

def realBin (F : ℝ → ℝ) (t : ℝ) (n : ℕ) (x : ℝ) : ℤ :=
  ⌊(2:ℝ)^n * (F x + t*x)⌋

theorem divide_entropy {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc 0 1))
    (D : ℕ) (hD : 0 < D) (u : ℤ) (t : ℝ) (he : (u:ℝ) = D*t) (n : ℕ) :
    shannon (realBin (fun x => F x / D) t n) ≤ shannon (bin F u n) := by
  obtain ⟨S,hS⟩ := bin_range hF u n
  have eq : realBin (fun x => F x / D) t n = (fun i : ℤ => i / (D:ℤ)) ∘ bin F u n := by
    funext x
    simp only [Function.comp_apply, bin, realBin, ← Int.floor_div_natCast, he]
    congr 1
    have hp : 0 < (D:ℝ) := by positivity
    field_simp
  rw [eq]
  exact coarsen _ _ _ (measurable_bin hF u n) hS

#print axioms divide_entropy
end Smooth
