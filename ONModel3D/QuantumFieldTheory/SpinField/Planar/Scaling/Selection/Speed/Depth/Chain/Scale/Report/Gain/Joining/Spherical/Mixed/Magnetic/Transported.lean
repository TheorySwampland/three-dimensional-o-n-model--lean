module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Carries

/-! At each projection the two charts have identical contraction coefficients.
The uncontracted terms still satisfy the same change of variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open Speed.Depth.Radial.Magnetic.Word
open Atlas (openDomain)
open QFTInfra.Foundation (radius)
variable {κ J : Type} [CommRing J] {z w u : Atlas.Space}
    {x y : Space J} {L : Space J →ₗ[J] J}
    {n i : ℕ} {B : Spacing} {q : Sphere}

namespace Carries

theorem sub {a b : Space J} (h : Carries z w x y) (h' : Carries z w a b) :
    Carries z w (x - a) (y - b) :=
  ⟨Submodule.sub_mem _ h.1 h'.1,by rw [map_sub,h.2,h'.2]⟩

theorem mul {a b : Space J} (h : Carries z w x y) (h' : Carries z w a b) :
    Carries z w (x * a) (y * b) :=
  ⟨allow_mul h.1 h'.1,by rw [map_mul,h.2,h'.2]⟩

theorem value (h : Carries z w x y) (hc : Compatible L (induced L z w) z w) : L x = L y :=
  (hc.apply h.1).symm.trans (congrArg L h.2)

variable [Fintype κ] [Algebra ℝ J] (b : Book κ) (D : Module.End J (κ → J))

theorem through (hx : Carries z w x y)
    (hu : ‖u‖ = 1) (hz : ‖z‖ = 1) (hc : Compatible L (induced L z w) z w)
    (hb : 1 ≤ B.val) (h : usable u z q B n) (h' : usable u w q B n)
    (hi : i ≤ n+1) :
    Carries z w (chain b L D B z u q x i) (chain b L D B w u q y i) := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    have hj := Nat.le_of_succ_le_succ hi
    have hprev := ih (Nat.le_succ_of_le hj)
    rw [chain,chain,project,project,strips,strips]
    refine hprev.sub (sum fun j _ => ?_)
    simp only [Function.comp_apply]
    have he (k : κ) := ((rear b hu hz hb h h' hj k).mul hprev).value hc
    simp_rw [he]
    exact (front b hu hz hb h h' hj j).smul _

end Carries

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic
end
