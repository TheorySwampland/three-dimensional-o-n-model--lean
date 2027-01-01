module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Ready
import Mathlib.Tactic.Positivity

/-! Lift the retained projection and canonical representative to
the three-component carrier. The ordinary component contains the
entire boundary coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Carrier

variable {E G U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ℝ}

open Tower QFTInfra.Foundation
variable {b : ℕ} {γ c K : ℝ} (f : Tower.Kernel E U b γ c C)

def lift (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] (T : E →L[ℝ] E) :
    State E G →L[ℝ] State E G :=
  pure.comp (T.comp regular)

def widen (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] (z : Point 2) :
    First.Layer (lift G (f.T z)) (coordinate f.q) (insert f.s) f.L C ((b:ℝ)^(-γ)) where
  A := insert ((f.w z).A)
  read := retract _ _ (f.w z).read
  low := fun v => congrArg (pure (G := G)) ((f.w z).low v)
  cost := (insert_bound _).trans (f.w z).cost
  high := by
    intro v hv
    have hc := zero_le_one.trans f.one
    change ‖pure (G := G) (f.T z v.1.1)‖ ≤ _
    rw [pure_norm]
    exact ((f.w z).high _ hv).trans
      (mul_le_mul_of_nonneg_left (first v) (by positivity))

def kernel (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] :
    Tower.Kernel (State E G) U b γ c C where
  q := coordinate f.q
  s := insert f.s
  T := fun z => lift G (f.T z)
  L := f.L
  w := widen f G
  one := f.one
  back := f.back
  close := f.close

variable {q : E →L[ℝ] U} {s j : U →L[ℝ] E} {T : Point 2 → E →L[ℝ] E}
    {e : ℝ}

theorem ready (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]
    (h : Ready b γ c C K e q s j T) :
    Ready b γ c C K e (coordinate q) (insert s) (insert j) (fun z => lift G (T z)) := by
  refine ⟨?_,(coordinate_bound _).trans h.read,(insert_bound _).trans h.write,
    (insert_bound _).trans h.initial,h.correction,h.error⟩
  obtain ⟨g,rfl,rfl,rfl⟩ := h.cell
  exact ⟨kernel g G,rfl,rfl,rfl⟩

end Carrier


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
