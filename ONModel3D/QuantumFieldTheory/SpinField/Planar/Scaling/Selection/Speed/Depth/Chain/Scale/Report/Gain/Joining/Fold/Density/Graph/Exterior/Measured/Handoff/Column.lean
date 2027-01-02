module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Current
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Split

/-! Collect the consecutive current responses into one linear form on the original word algebra, retaining the whole power series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Handoff

open Finset Network
open Network.Flow (Frame Sphere Fit Tuning Hulled Legal)
open Flow.Mark (Book Space Leg token)
open WordJet (Direction testNorm)
open QFTInfra.Foundation (Point radius)
open Reconcile.Dynamic (dual state)
open scoped Classical Matrix Topology

variable {κ : Type}
open Flow.Mark (affine)
open PowerSeries (coeff C)
open Relay.Era (recent)
variable [Fintype κ] [DecidableEq κ] (b : Book κ) (F : Frame κ)
    (L : Space Direction →ₗ[Direction] Direction) (g q : Sphere)
    (T : ℕ → κ → ℕ → ℝ) (m : ℕ) (X : Space Direction)

def column : Space Direction →ₗ[Direction] Direction :=
  ∑ l ∈ range m, ∑ i, PowerSeries.mk (T (l+1) i) •
    L.comp (LinearMap.mul Direction _ (Limb.current b F L q l i))

theorem column_apply :
    column b F L q T m X =
      ∑ l ∈ range m, ∑ i, L (X * Limb.current b F L q l i) * PowerSeries.mk (T (l+1) i) := by
  simp only [column,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearMap.mul_apply_apply,smul_eq_mul]
  exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by rw [mul_comm,mul_comm _ X]

theorem coefficient (k : ℕ) :
    coeff k (column b F L q T m X) =
      recent (fun l i h => coeff h (L (X * Limb.current b F L q l i))) T m k := by
  rw [column_apply,map_sum,recent,sum_comm (s := range (k+1))]
  refine sum_congr rfl fun l _ => ?_
  simp only [map_sum,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_mk]
  rw [sum_comm]

theorem vacuum (hL : L 1 = 1) : column b F L q T m 1 = 0 := by
  rw [column_apply]
  refine sum_eq_zero fun l _ => sum_eq_zero fun i _ => ?_
  rw [Limb.pair_current,hL]
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Handoff
end
