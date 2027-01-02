module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Port
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Measured.Cover

/-! Read the signed derivative in the actual reflected chart with
bounded input and output companions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open Atlas (Cell)
open Projection.Carrier (State)
open scoped Classical

variable {W G : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {ε H k : ℝ} {n : ℕ}

local notation "C" => State W (sheet ε)

set_option maxHeartbeats 1000000

variable {b : ℕ} (A : Cell (n*b) → W →L[ℝ] sheet ε)
    (B : Cell n → W →L[ℝ] sheet ε)
    (i : Cell (n*b)) (j : Cell n) (D : State W (sheet ε) →L[ℝ] State W (sheet ε))

def localMap : C →L[ℝ] C :=
  Carrier.change (A (Orientation.choose i)) (B (Orientation.choose j))
    (turn (side ε i) (side ε j) D)

theorem localMap_apply (x : C) :
    pack B j (localMap A B i j D x) = D (pack A i x) := by
  rw [pack_apply,pack_apply,localMap,Carrier.change_action,turn_apply,
    LinearIsometryEquiv.apply_symm_apply]

open Tower
open QFTInfra.Foundation (Point)

variable {I E : Type} [TopologicalSpace I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Course I E W} {m : ℕ} {v : I} {γ c L K e R : ℝ} {z : Point 2}

omit [TopologicalSpace I] in
theorem local_aligned (w : Projection.Measured.Cover f b m v γ c L K e H R)
    (hb : 0 < b) (hγ : 3 ≤ γ) (hR : 0 ≤ R)
    (hA : ∀ x, ‖A x‖ ≤ H) (hB : ∀ x, ‖B x‖ ≤ H)
    (hD : Carrier.Aligned f.q f.s (f.T m v z) D z ((b:ℝ)^(-γ)) c R)
    (hd : Carrier.Blind D) :
    Carrier.Aligned f.q f.s (f.T m v z) (localMap A B i j D) z ((b:ℝ)^(-γ)) c L :=
  w.aligned hb hγ hR (hA _) (hB _) (turn_aligned _ _ hD) (turn_blind _ _ hd)

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
