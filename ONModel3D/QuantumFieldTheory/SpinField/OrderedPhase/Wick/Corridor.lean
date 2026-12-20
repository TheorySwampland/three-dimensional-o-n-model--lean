module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Escape
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith

/-! The open set left by all slots other than a chosen pair. Shrinking
the neighborhoods to a third of the escape gap keeps the two translated
closed supports in this set for every real translation parameter. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open QFTInfra.Foundation Filter
open Critical (RealTest)
open scoped Topology

variable {n : ℕ}

def corridor (i j : Fin n) (f : Fin n → RealTest) : Set (Point 2) :=
  {x | ∀ k, k ≠ i → k ≠ j → x ∉ tsupport (⇑(f k))}

theorem isOpen_corridor (i j : Fin n) (f : Fin n → RealTest) : IsOpen (corridor i j f) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  change ∀ᶠ y in 𝓝 x, ∀ k, k ≠ i → k ≠ j → y ∉ tsupport (⇑(f k))
  refine eventually_all.mpr fun k => eventually_all.mpr fun hki =>
    eventually_all.mpr fun hkj => ?_
  exact (isClosed_tsupport (⇑(f k))).isOpen_compl.mem_nhds (hx k hki hkj)

theorem corridor_comm (i j : Fin n) (f : Fin n → RealTest) :
    corridor i j f = corridor j i f :=
  Set.ext fun _ => ⟨fun h k hkj hki => h k hki hkj, fun h k hki hkj => h k hkj hki⟩

theorem exists_corridor_radius (x : Config 2 n) (i j : Fin n)
    (hx : ∀ k : Fin n, k ≠ i → k ≠ j → x i ≠ x k ∧ x j ≠ x k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : Fin n → RealTest,
      (∀ k y, f k y ≠ 0 → dist y (x k) < δ) →
      ∃ w : Point 2, w ≠ 0 ∧ ∀ t : ℝ,
        tsupport (⇑((f i).compSubConstCLM ℝ (t • w))) ⊆ corridor i j f ∧
        tsupport (⇑((f j).compSubConstCLM ℝ (t • w))) ⊆ corridor i j f := by
  obtain ⟨w,d,hw,hd,H⟩ := exists_escape_direction x i j hx
  refine ⟨d / 3, by positivity, fun f hf => ⟨w,hw,fun t => ?_⟩⟩
  have hs (k : Fin n) : tsupport (⇑(f k)) ⊆ Metric.closedBall (x k) (d / 3) :=
    closure_minimal (fun y hy => (hf k y hy).le) Metric.isClosed_closedBall
  have h (a : Fin n) (ha : ∀ k, k ≠ i → k ≠ j → d ≤ dist (x a + t • w) (x k)) :
      tsupport (⇑((f a).compSubConstCLM ℝ (t • w))) ⊆ corridor i j f := by
    intro y hy k hki hkj hk
    have hy' : y - t • w ∈ tsupport (⇑(f a)) :=
      tsupport_comp_subset_preimage (⇑(f a)) (Homeomorph.subRight (t • w)).continuous hy
    have hd₁ := Metric.mem_closedBall.mp (hs a hy')
    rw [dist_sub_eq_dist_add_left, dist_comm] at hd₁
    have hd₂ := Metric.mem_closedBall.mp (hs k hk)
    have h₀ := (ha k hki hkj).trans (dist_triangle (x a + t • w) y (x k))
    linarith only [hd, hd₁, hd₂, h₀]
  exact ⟨h i (fun k hi hj => (H k hi hj t).1), h j (fun k hi hj => (H k hi hj t).2)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
