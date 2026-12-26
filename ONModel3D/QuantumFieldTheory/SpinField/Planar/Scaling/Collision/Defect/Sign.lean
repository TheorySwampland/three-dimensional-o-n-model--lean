module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Defect.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Table
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.StateSign

/-! For a repeated positive charge the magnetic defect equals twice the
graph deficit. This identity also holds for signed compact windows.
The graph inequalities pass to the same law without changing the unit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical Filter StatisticalMechanics.PhaseDiagram.Decay

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {f u v : RealTest}

private theorem compact_pair (hf : HasCompactSupport ⇑f) (hu : HasCompactSupport ⇑u) :
    ∀ a ∈ [f,u], HasCompactSupport ⇑a := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> assumption

private theorem law_defect (ν : State) (hS : IsRawField S) (z : UnitFn) (a : Spacing)
    (hf : HasCompactSupport ⇑f) (hu : HasCompactSupport ⇑u) (hv : HasCompactSupport ⇑v) :
    defect (law ν S z a) f f u v =
      2 * Graph.State.deficit 0 1 ν (Split.weight z a f) (Split.weight z a u)
        (Split.weight z a v) := by
  let w := Split.weight z a
  have ht (g : RealTest) (hg : HasCompactSupport ⇑g) :
      (moment (law ν S z a) [f] [g]).re = Graph.State.two 0 1 ν (w f) (w g) :=
    Split.table ν hS z a (p := [f]) (n := [g]) (by simpa using hf) (by simpa using hg)
  have hw : (moment (law ν S z a) [f,f] [u,v]).re =
      Duration.windowed 0 1 ν {w f, w f} {w u, w v} :=
    Split.table ν hS z a (compact_pair hf hf) (compact_pair hu hv)
  rw [defect, ht u hu, ht v hv, hw, Graph.State.deficit]
  dsimp only [w]
  ring

/-- The repeated window is allowed to change sign. The two nonnegative
windows on the opposite side can be different. -/
theorem Input.defect_self_nonneg (h : Input ν S z μ Δ) (hf : HasCompactSupport ⇑f)
    (hu : Window u) (hv : Window v) : 0 ≤ defect μ f f u v := by
  refine ge_of_tendsto (tendsto_defect h.limit f f u v) (Eventually.of_forall fun a => ?_)
  rw [law_defect ν h.raw z a hf hu.1 hv.1]
  exact mul_nonneg zero_le_two
    (Graph.State.deficit_nonneg (NonGaussian.Threshold.state_of_free h.free) (by decide) _
      (Split.weight_nonneg z a hu) (Split.weight_nonneg z a hv))

/-- For a fixed nonnegative repeated window, the two opposite slots give
a positive semidefinite form on signed compact tests. -/
theorem Input.defect_fixed_sq_le (h : Input ν S z μ Δ) (hf : Window f)
    (hu : HasCompactSupport ⇑u) (hv : HasCompactSupport ⇑v) :
    defect μ f f u v ^ 2 ≤ defect μ f f u u * defect μ f f v v := by
  refine le_of_tendsto_of_tendsto' ((tendsto_defect h.limit f f u v).pow 2)
    ((tendsto_defect h.limit f f u u).mul (tendsto_defect h.limit f f v v)) fun a => ?_
  rw [law_defect ν h.raw z a hf.1 hu hv, law_defect ν h.raw z a hf.1 hu hu,
    law_defect ν h.raw z a hf.1 hv hv, mul_pow, mul_mul_mul_comm (2 : ℝ) _ 2 _, ← sq]
  exact mul_le_mul_of_nonneg_left
    (Graph.State.deficit_sq_le (NonGaussian.Threshold.state_of_free h.free) (by decide)
      (Split.weight_nonneg z a hf) _ _) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
