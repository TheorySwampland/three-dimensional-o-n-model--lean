module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Slot.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Shift
import Mathlib.Tactic.Positivity

/-! A neighborhood of the identity controls every signed power against the phase discount. In that neighborhood a time shift acts by transporting the original input column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Slot

open Filter Finset MeasureTheory Network
open Network.Flow (Frame Wide Symbol Weight)
open Fold.Time
open Touch.Halo (slot slot_pull)
open Real (exp log)
open scoped Topology Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 1536
set_option maxRecDepth 5000

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type} {F : Frame κ} {o : F.Tables} {δ τ : ℝ} {a b : P → ℝ}
    {Y : F.Quantity o P} {e : P → ℤ}

open Chart.Phase (along geometric)
open Resolve (branch upper lower)
open scoped _root_.Ring
variable {r : ℕ} {θ : ℝ}
local notation "G₀" => Fin r → ℝ
local notation "M₀" => (Fin r → ℝ) →L[ℝ] Fin r → ℝ
variable {M : M₀}

def Admissible (τ : ℝ) (M : M₀) : Prop :=
  ∀ (x : G₀) (i : Fin r), Summable (fun n : ℤ => |along M n x i| * τ^n.natAbs)

theorem admits (ht : 0 < τ) (hθ : θ ∈ Set.Ioo τ 1) :
    ∀ᶠ A : M₀ in 𝓝 1, Admissible τ A := by
  have hp := ht.trans hθ.1
  have hs : Summable (fun n : ℤ => (τ/θ)^n.natAbs) := by
    have h := summable_geometric_of_lt_one (div_pos ht hp).le
      ((div_lt_one hp).mpr hθ.1)
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa using h
  filter_upwards [Resolve.valid (X := Fin r → ℝ) (G := Fin r → ℝ)
    (show θ ∈ Set.Ioo (0:ℝ) 1 from ⟨hp,hθ.2⟩)] with A h x i
  let D := ((Resolve.forward (Fin r → ℝ) θ A).prod (Resolve.backward (Fin r → ℝ) θ A))
    (ContinuousLinearMap.id ℝ _)
  refine Summable.of_norm_bounded (hs.mul_right (‖D‖*‖x‖)) fun n => ?_
  have hd : ‖branch n D x i‖ ≤ ‖D‖ * ‖x‖ :=
    (norm_le_pi_norm _ _).trans (((branch n D).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (Resolve.branch_bound D n) (norm_nonneg _)))
  unfold D at hd
  rw [Resolve.branch_analytic h.1 h.2.1 h.2.2] at hd
  change ‖θ^n.natAbs * along A n x i‖ ≤ _ at hd
  rw [norm_mul,Real.norm_of_nonneg (pow_pos hp _).le,Real.norm_eq_abs] at hd
  rw [Real.norm_of_nonneg (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (pow_pos (div_pos ht hp) _).le)
  rw [div_pow,← mul_assoc,div_mul_cancel₀ _ (pow_pos hp _).ne',mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Slot
end
