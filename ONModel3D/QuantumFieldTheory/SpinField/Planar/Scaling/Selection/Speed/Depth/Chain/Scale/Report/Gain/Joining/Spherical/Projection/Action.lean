module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Average

/-! Reflect all levels of one chain and average only the distributed
backward maps. The projections, forward maps and microscopic
correction are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

variable {m : ℕ} {X : Fin (m+1) → Type*} [∀ i, Fintype (X i)]
    {V : Fin (m+1) → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ C : ℝ}

namespace System

structure Action (s : System V X E Z C) where
  low : ∀ i, (X i → E) ≃ₗᵢ[ℝ] (X i → E)
  high : ∀ i, V i ≃ₗᵢ[ℝ] V i
  move : Z → Z
  twice : ∀ i, Function.Involutive (low i)
  read : ∀ i v, s.Q i (high i v) = low i (s.Q i v)
  insert : ∀ i x, s.S i (low i x) = high i (s.S i x)
  layer : ∀ (j : Fin m) v, s.A j (high j.castSucc v) = high j.succ (s.A j v)
  spatial : ∀ z i x, s.W z i (low i x) = low i (s.W (move z) i x)
  field : ∀ z i v, s.P z i (high i v) = high i (s.P (move z) i v)

namespace Action

variable {s : System V X E Z C} (a : s.Action)

def mirror (j : Fin m) :
    Mirror (s.Q j.succ) ((s.A j).comp (s.S j.castSucc)) (fun z => s.r z j.castSucc)
      (fun z => s.r z j.succ) (fun z => s.P z j.succ) where
  L := a.low j.castSucc
  M := a.low j.succ
  N := a.high j.succ
  move := a.move
  left := a.twice _
  right := a.twice _
  read := a.read _
  step x := by rw [ContinuousLinearMap.comp_apply,a.insert,a.layer]; rfl
  source z := a.spatial z _
  target z y := by
    have h := congrArg (a.low j.succ) (a.spatial z j.succ (a.low j.succ y))
    rw [a.twice,a.twice] at h
    exact h.symm
  field z := a.field z _

def balanced : System V X E Z C :=
  { s with back := fun j => (s.back j).average ((a.mirror j).reflected (s.back j)) }

theorem balanced_control (h : s.Control ρ) : a.balanced.Control ρ :=
  ⟨h.one,h.positive,h.small,h.margin,h.read,h.insert,h.input,h.high,
    h.evaluate,h.represent,h.start,h.spatial⟩

def transport : Locality.Transport a.balanced.chain a.balanced.chain where
  field i := (a.high i).toLinearEquiv.toLinearMap
  low i := (a.low i).toLinearEquiv.toLinearMap
  project i := a.read i
  back j := (a.mirror j).symmetric (s.back j)

end Action

end System

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
