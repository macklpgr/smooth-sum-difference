import Radices
import Dimension

open Filter Finset
noncomputable section
namespace Smooth

/-- The upper bound in the third row of Theorem 1 for integer slopes. -/
theorem relaxed_construction (T : Finset ℤ) (hT : T.Nonempty) (L : ℝ → ℝ)
    (hm : MonotoneOn L (Set.Ici 1)) (hl : Tendsto L atTop atTop) :
    ∃ F : ℝ → ℝ, ContinuousOn F (Set.Icc 0 1) ∧ F 0 = 0 ∧ F 1 = 0 ∧
      Modulus F L ∧ upper T hT F ≤ d T ∧ Controlled T hT F (d T) := by
  obtain ⟨B,hB,hg⟩ := family T hT
  obtain ⟨τ,hmτ,ht,hs,hr⟩ := schedule B L hm hl
  obtain ⟨s,he,hc⟩ := assemble T B τ hB hg hmτ
  have slow : s.Slow := by rw [Scheme.Slow, he]; exact hs
  refine ⟨s.F, s.continuous slow, s.ends.1, s.ends.2, s.modulus L hm 1 one_pos ?_,
    (fun h : Controlled T hT s.F (d T) => And.intro h.upper_le h)
      (upper_bound T hT s slow _ le_rfl ?_)⟩
  · rw [he]
    simpa only [Function.comp_apply, one_mul] using hr
  · intro q hq
    obtain ⟨k,hk⟩ := small_slack hq
    exact hc q k hk.le (ht.eventually (eventually_ge_atTop k))

/-- The upper bound in the second row of Theorem 1 for integer slopes. -/
theorem critical_construction (T : Finset ℤ) (hT : T.Nonempty) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : ℝ → ℝ, ContinuousOn F (Set.Icc 0 1) ∧ F 0 = 0 ∧ F 1 = 0 ∧
      Modulus F (fun _ => 1) ∧ upper T hT F < d T + ε ∧
      ∃ a < d T + ε, Controlled T hT F a := by
  obtain ⟨B,hB,hg⟩ := family T hT
  obtain ⟨k,hk⟩ := small_slack (lt_add_of_pos_right (d T) hε)
  obtain ⟨s,he,hc⟩ := assemble T B (fun _ => k) hB hg monotone_const
  have slow : s.Slow := by
    rw [Scheme.Slow, he]
    exact eventually_ge_atTop (B k)
  have hp : (0:ℝ) < B k := by exact_mod_cast (show 0 < B k from lt_of_lt_of_le
    (by decide : 0 < 3) (hg k).1)
  have hb := upper_bound T hT s slow (d T + 3 * slack k) (by linarith [slack_pos k])
    (fun q hq => hc q k hq.le (Eventually.of_forall fun _ => le_rfl))
  refine ⟨s.F, s.continuous slow, s.ends.1, s.ends.2,
    s.modulus _ (fun _ _ _ _ _ => le_rfl) ((B k:ℝ)^4) (by positivity) ?_,
    lt_of_le_of_lt hb.upper_le hk, _, hk, hb⟩
  · rw [he]
    exact Eventually.of_forall fun _ => by simp

#print axioms relaxed_construction
#print axioms critical_construction
end Smooth
