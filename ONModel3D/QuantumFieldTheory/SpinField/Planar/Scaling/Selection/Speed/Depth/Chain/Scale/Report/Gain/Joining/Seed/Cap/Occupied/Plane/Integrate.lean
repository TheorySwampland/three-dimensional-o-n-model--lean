module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Exterior.Place

/-! Integrate a bounded measurable pair of local rows in both orders with the actual slot weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Slot (Local Mass price price_pos point)
open scoped Classical

variable {κ : Type} {G : Frame κ} {b : ℝ} {θ : Wide}
    {f : Local G b × Local G b → ℝ} {K : ℝ}

def integrate (T : Table.Map (Local G b × Local G b)) :
    Mass G b →L[ℝ] Mass G b →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ _ _ _) ((N.eval _).flip T)).comp N.product

theorem integrate_left (T : Table.Map (Local G b × Local G b)) (z : Mass G b) :
    Tested ((integrate T).flip z) :=
  ⟨N.average z T,fun _ => rfl⟩

theorem integrate_right (T : Table.Map (Local G b × Local G b)) (z : Mass G b) :
    Tested (integrate T z) :=
  ⟨N.average z (N.pre Prod.swap measurable_swap T),
    fun y => Letter.Period.Magnetic.Initial.swap z y T⟩

theorem integrate_at (T : Table.Map (Local G b × Local G b)) (x y : Local G b) :
    integrate T (point θ x) (point θ y) = Slot.price G θ.val x.val * Slot.price G θ.val y.val * T (x,y) := by
  change N.eval _ (N.product (point θ x) (point θ y)) T = _
  simp only [point,map_smul,_root_.smul_apply,N.product_dirac,N.eval_dirac,smul_eq_mul,
    mul_assoc,mul_left_comm]

theorem integrate_of_bound (hm : Measurable f)
    (hc : ∀ x y, |f (x,y)| ≤ K * (Slot.price G θ.val x.val * Slot.price G θ.val y.val)) :
    ∃ ψ : Mass G b →L[ℝ] Mass G b →L[ℝ] ℝ,
      (∀ z, Tested (ψ.flip z)) ∧ (∀ z, Tested (ψ z)) ∧
      ∀ x y, ψ (point θ x) (point θ y) = f (x,y) := by
  let W := fun z : Local G b × Local G b => Slot.price G θ.val z.1.val * Slot.price G θ.val z.2.val
  have hW : Measurable W :=
    ((Slot.measurable_price G _).comp (measurable_subtypeVal.comp measurable_fst)).mul
      ((Slot.measurable_price G _).comp (measurable_subtypeVal.comp measurable_snd))
  have hp (z) : 0 < W z := mul_pos (Slot.price_pos _ _ _) (Slot.price_pos _ _ _)
  have he (z) : ‖f z / W z‖ ≤ K := by
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (hp z),div_le_iff₀ (hp z)]
    exact hc z.1 z.2
  let T := Table.ofBound (fun z => f z / W z) (hm.div hW) K he
  refine ⟨integrate T,integrate_left T,integrate_right T,fun x y => ?_⟩
  rw [integrate_at]
  exact mul_div_cancel₀ _ (hp (x,y)).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
