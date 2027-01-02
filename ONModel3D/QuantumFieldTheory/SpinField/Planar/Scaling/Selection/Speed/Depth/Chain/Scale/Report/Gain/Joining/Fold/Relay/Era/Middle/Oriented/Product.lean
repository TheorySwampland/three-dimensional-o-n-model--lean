module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Zone
import Mathlib.Tactic.Linarith

/-! Keep the magnetic unit and color fixed when the second point is translated by either signed axial distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Oriented

open Critical Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Lag.Puncture
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m j : ℕ} {S : Finset Site}

def product (mark : Fin 2 → A → ℝ) (U : ℤ → Reference.Expansion ℕ A X)
    (s j : ℕ) (x : X) (a : Signal.Mark) (z : Site) (ha : a.1 ∈ S) (hz : z ∈ S) :=
  let f := Axial.point mark (Relay.Positive.divisor mark U s (-(j:ℤ)) x a.2.1) a.2.2 (S := S)
  f ⟨z,hz⟩ * f ⟨a.1,ha⟩

theorem room {κ : Type} (F : Flow.Frame κ) (hm : F.period = (width m:ℝ))
    {J d : ℕ} (hJ : 7 ≤ J) {z v : Site}
    (hz : ‖z‖ ≤ F.period^J) (hc : ‖z+v‖ ≤ F.period^J)
    (hd : (d:ℝ) ≤ F.period^J) (hj : ((j^2:ℕ):ℝ) ≤ F.period^J) :
    Axial.Room (Layout.size m J) j z d v := by
  have hv : ‖v‖ ≤ 2*F.period^J := by
    have ht := norm_sub_le (z+v) z
    rw [add_sub_cancel_left] at ht
    linarith only [ht,hz,hc]
  have hh := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr hJ) (pow_pos F.period_pos J).le
  rw [Nat.cast_ofNat] at hh
  unfold Axial.Room
  rw [Layout.size,Nat.cast_mul,Nat.cast_pow (width m),← hm]
  linarith only [hc,hz,hv,hd,hj,hh,(pow_pos F.period_pos J)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Oriented
end
