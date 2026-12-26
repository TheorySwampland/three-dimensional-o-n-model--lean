module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Mixed.Flow
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Base.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Derivative
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Propagate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Rotation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Smooth

/-! Linear comparison for the signed response of `xy-cft/endpoint/finite.md`.
The list Y is active in both tables. The rotated list X is exposed only
in the positive table, permitting extra stops. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram

variable {I E : Type} [Fintype I] [Fintype E]

theorem Pays.nonneg {g : Graph I E} {w : I → ℝ} {K : ℝ} {P : Test I}
    (hp : Pays g w P K) (hP : Smooth P) (r : I → ℝ) (hr : 0 ≤ r) (h1 : r ≤ 1)
    (p : XY.Charge I) (X : List I) : 0 ≤ scan g P r p X := by
  classical
  refine (propagates g hP).nonneg hr h1 ?_ p X
  intro s hs hs' q
  exact (mul_nonneg (le_max_left _ _) (scan_one_nonneg g hs q)).trans
    (hp s hs (hs'.trans h1) q)

theorem mixed (g : Graph I E) {w : I → ℝ} {K ε : ℝ} {P : Test I}
    (hw : 0 ≤ w) (he : |ε| ≤ 1) (hP : Smooth P) (hp : Pays g w P K)
    (p : XY.Charge I) (X Y : List I) :
    0 ≤ scan g (reward w K ε X) 1 p Y + scan g P 1 p (Y ++ X) := by
  classical
  have h := (propagates g (Smooth.reward w K ε X)).mixed (propagates g hP) (hp.nonneg hP) X
  exact h.nonneg zero_le_one le_rfl (fun r hr h1 q => rotation g hw he hP hp r hr h1 q X) p Y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response
