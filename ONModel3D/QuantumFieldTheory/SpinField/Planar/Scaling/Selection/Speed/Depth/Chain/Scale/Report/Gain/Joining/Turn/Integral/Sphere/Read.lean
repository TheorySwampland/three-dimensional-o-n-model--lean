module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Region

/-! Evaluate a measured shell with both the mass cutoff and the pointwise price retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Sphere

open Network Network.Flow MeasureTheory
open QFTInfra.Foundation (Point radius)
open Joint.Density (covered cover_form ChargedAt)
open scoped Classical
variable {κ : Type} {F : Frame κ} {T : Tuning κ} {W : Flow.Family → ℝ}
    {o : F.Tables} {P : Type} [MeasurableSpace P] {d : ℕ}
    (E : F.Quantity o (Frame.Place d)) (he : E.weight = F.placed d)
    (σ : P → Flow.Family) (hσ : Measurable σ)
    (Z : Set (P × Point 2)) (hZ : MeasurableSet Z)
    (τ : P → Flow.Family) (hτ : Measurable τ)

local notation "price" => F.diagram.pull τ hτ

def read (m : ℕ) : F.Quantity o (P × Fin d) :=
  F.denseAt E he m σ hσ Z hZ (fun _ => 1) measurable_const (fun _ => one_pos) price

set_option maxHeartbeats 900000 in
theorem expression (m : ℕ) (a : P) (j : Fin d) :
    (read E he σ hσ Z hZ τ hτ m).form W (a,j) =
      if Fair volume (F.grain m σ Z) (fun _ => 1) F.bound (a,j) then
        ∫ y, F.grain m σ Z ((a,j),y) *
          (if ChargedAt F m σ price a y then E.form W (σ a,F.around m (σ a) y,j) else 0)
      else 0 := by
  let C := (price).pull (Prod.fst : P × Fin d → P) measurable_fst
  let S := covered E m σ hσ price
  let A := fun _ : P × Fin d => (1:ℝ)
  by_cases hf : Fair volume (F.grain m σ Z) A F.bound (a,j)
  · rw [ite_eq_left hf]
    refine (Symbol.average_form S C rfl (F.measurable_grain m hσ hZ)
      (measurable_const : Measurable A) (fun _ => one_pos) F.bound_nonneg W hf).trans ?_
    refine integral_congr_ae (.of_forall fun y => ?_)
    exact congrArg (_ * ·) (cover_form E he m σ hσ price a y j W)
  rw [ite_eq_right hf]
  change Weight.trim C (C.grow A measurable_const (fun _ => one_pos)) A 1 (a,j) *
    (∫ y, fairKernel volume (F.grain m σ Z) A F.bound ((a,j),y) * S.form W ((a,j),y)) = 0
  simp only [fairKernel,ite_eq_right hf,zero_mul,integral_zero,mul_zero]

theorem actual {a : P} (j : Fin d) (hw : (σ a).1 ≠ 0)
    (hr : Room.Region F T F.bound (σ a) (τ a) {y | (a,y) ∈ Z} 1) :
    (read E he σ hσ Z hZ τ hτ T.fine).form W (a,j) =
      ∫ y, F.grain T.fine σ Z ((a,j),y) * E.form W (σ a,F.around T.fine (σ a) y,j) := by
  have hg := (hr.mass hw).fair (σ := σ) (Z := Z) (p := a) (f := fun _ => 1) j
  rw [expression,ite_eq_left hg]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  by_cases hy : (a,y) ∈ Z
  · have hc : ChargedAt F T.fine σ price a y := hr.price hw y hy
    rw [ite_eq_left hc]
  have hz : F.grain T.fine σ Z ((a,j),y) = 0 := Set.indicator_of_notMem hy _
  rw [hz,zero_mul,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Sphere
end
