module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Root
public import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-! The space of compatible copies of activities at all their roots.
The ambient space carries the maximum of the rootwise sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

structure Canvas (X : Type*) where
  live : Finset (Finset X)
  active : ∀ s ∈ live, s.Nonempty
  point : ∀ x : X, {x} ∈ live

namespace Canvas

variable {X : Type*} [Fintype X] (c : Canvas X)
    (𝕜 : Type*) [NontriviallyNormedField 𝕜] (G : Finset X → Type*)
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace 𝕜 (G s)]

abbrev Values := (s : ↥c.live) → G s.val

abbrev Rows := X → PiLp 1 (fun s : ↥c.live => G s.val)

def spread : c.Values G →L[𝕜] c.Rows G :=
  ContinuousLinearMap.pi fun x =>
    (PiLp.continuousLinearEquiv 1 𝕜 (fun s : ↥c.live => G s.val)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun s => if x ∈ s.val then ContinuousLinearMap.proj s else 0)

omit [Fintype X] in
theorem spread_apply (v : c.Values G) (x : X) (s : ↥c.live) :
    c.spread 𝕜 G v x s = if x ∈ s.val then v s else 0 := by
  change (if x ∈ s.val then (ContinuousLinearMap.proj s : c.Values G →L[𝕜] G s.val)
    else 0) v = _
  split <;> rfl

def root (s : ↥c.live) := (c.active s.val s.property).choose

def recover : c.Rows G →L[𝕜] c.Values G :=
  ContinuousLinearMap.pi fun s => (PiLp.proj 1 (fun j : ↥c.live => G j.val) s).comp
    (ContinuousLinearMap.proj (c.root s))

omit [Fintype X] in
theorem inverse : Function.LeftInverse (c.recover 𝕜 G) (c.spread 𝕜 G) := by
  intro v
  funext s
  change c.spread 𝕜 G v (c.root s) s = v s
  rw [spread_apply,ite_eq_left (show c.root s ∈ s.val from (c.active s.val s.property).choose_spec)]

def space : Submodule 𝕜 (c.Rows G) := (c.spread 𝕜 G).range

instance complete [∀ s, CompleteSpace (G s)] : CompleteSpace ↥(c.space 𝕜 G) := by
  have h : (c.spread 𝕜 G).HasLeftInverse := ⟨_,c.inverse 𝕜 G⟩
  exact IsClosed.completeSpace_coe (hs := h.isClosed_range)

def chart : c.Values G ≃L[𝕜] ↥(c.space 𝕜 G) where
  toFun v := ⟨c.spread 𝕜 G v,v,rfl⟩
  invFun w := c.recover 𝕜 G w.val
  left_inv := c.inverse 𝕜 G
  right_inv w := by
    obtain ⟨v,hv⟩ := w.property
    change c.spread 𝕜 G v = w.val at hv
    exact Subtype.ext (show c.spread 𝕜 G (c.recover 𝕜 G w.val) = w.val by rw [← hv,c.inverse 𝕜 G v])
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  continuous_toFun := (c.spread 𝕜 G).continuous.subtype_mk _
  continuous_invFun := (c.recover 𝕜 G).continuous.comp continuous_subtypeVal

end Canvas

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
