module

public import Mathlib.Analysis.Convex.FunctionTopology
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact

/-! The quadratic penalty limit in sphere.md. A directed open cover
turns pointwise strict upper bounds into a single penalty threshold. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open Filter Set
open scoped Topology

theorem tendsto_penalty {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    {f Y : Ω → ℝ} {b : ℝ} (hf : Continuous f) (hY : Continuous Y) (hb : ∃ x, Y x = b) :
    Tendsto (fun C : ℝ => sSup (range fun x => f x - C * (Y x - b) ^ 2)) atTop
      (𝓝 (sSup (f '' {x | Y x = b}))) := by
  let S := {x | Y x = b}
  have hs : S.Nonempty := hb
  have hsc : IsCompact S := (isClosed_eq hY continuous_const).isCompact
  let g (C : ℝ) (x : Ω) := f x - C * (Y x - b) ^ 2
  have hg (C : ℝ) : Continuous (g C) :=
    hf.sub (continuous_const.mul ((hY.sub continuous_const).pow 2))
  have hlow (C : ℝ) : sSup (f '' S) ≤ sSup (range (g C)) := by
    refine csSup_le (hs.image f) ?_
    rintro _ ⟨x, hx, rfl⟩
    apply le_csSup (isCompact_range (hg C)).bddAbove
    exact ⟨x, by simp [g, show Y x = b from hx]⟩
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun C => ha.trans_le (hlow C),
    fun a ha => ?_⟩
  let U (C : ℝ) := {x | g C x < a}
  have hopen (C : ℝ) : IsOpen (U C) := isOpen_lt (hg C) continuous_const
  have hmono : Monotone U := by
    intro C D h x hx
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right h (sq_nonneg (Y x - b))) (f x)).trans_lt hx
  have hcover : univ ⊆ ⋃ C, U C := by
    intro x _
    apply mem_iUnion.mpr
    by_cases he : Y x = b
    · have hl : f x ≤ sSup (f '' S) :=
        le_csSup (hsc.image hf).bddAbove (mem_image_of_mem f he)
      exact ⟨0, by simpa only [U, mem_ofPred_eq, g, zero_mul, sub_zero] using hl.trans_lt ha⟩
    · have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr he)
      obtain ⟨C, hC⟩ := exists_gt ((f x - a) / (Y x - b) ^ 2)
      exact ⟨C, sub_lt_comm.mp ((div_lt_iff₀ hp).mp hC)⟩
  obtain ⟨C, hC⟩ := isCompact_univ.elim_directed_cover U hopen hcover hmono.directed_le
  filter_upwards [eventually_ge_atTop C] with D hD
  have hn : (range (g D)).Nonempty := ⟨_, mem_range_self hs.choose⟩
  obtain ⟨x, hx⟩ := (isCompact_range (hg D)).sSup_mem hn
  exact hx ▸ (show g D x < a from hmono hD (hC (mem_univ x)))

/-- Pointwise convergence is only required on the set of concavity. -/
theorem concaveOn_of_tendsto {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {l : Filter ι} [l.NeBot] {s : Set E} {F : ι → E → ℝ} {f : E → ℝ}
    (hc : ∀ᶠ n in l, ConcaveOn ℝ s (F n))
    (ht : ∀ x ∈ s, Tendsto (fun n => F n x) l (𝓝 (f x))) :
    ConcaveOn ℝ s f := by
  obtain ⟨n, hn⟩ := hc.exists
  refine ⟨hn.1, ?_⟩
  intro x hx y hy a b ha hb hab
  refine le_of_tendsto_of_tendsto (((ht x hx).const_mul a).add ((ht y hy).const_mul b))
    (ht _ (hn.1 hx hy ha hb hab)) ?_
  exact hc.mono fun _ h => h.2 hx hy ha hb hab

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
