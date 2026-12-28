module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing.Iterate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Update

/-! Match the stress slots to their physical centers. Their actual
one-wall costs can grow like the inverse cubes of the final spacings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Stress.Fixed.Construction (boxWord prediction_wall)
open Stress.Fixed.Construction.Transfer (group_bounded)
open Stress.Fixed.Gap.Compact (ApartAt)
open Packing (sites History price weight)

variable {E : Type*} [NormedAddCommGroup E] {S : Finset E}
  {k r R p : ℕ} {X Z : Observable} {A C U L M : ℝ}

def Prices (S : Finset E) (M : ℝ) (f : Fin k → ℝ) : Prop :=
  ∃ e : Fin k ≃ ↥S, ∀ i, f i ≤ M * Packing.weight (Packing.radius S (e i).val)

theorem Prices.product {f : Fin k → ℝ} (h : Prices S M f) (hf : ∀ i, 0 ≤ f i) :
    (∏ i, f i) ≤ M^k * price S := by
  obtain ⟨e,h⟩ := h
  refine (Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => hf i)
    (fun i _ => h i)).trans_eq ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply congrArg (M^k * ·)
  exact (e.prod_comp (fun x => Packing.weight (Packing.radius S x.val))).trans
    (Finset.prod_attach S (fun x => Packing.weight (Packing.radius S x)))

theorem prediction_nonneg {X : Observable} (h : IsBoundedObservable X) (k : ℕ) :
    0 ≤ prediction X k := by
  rw [prediction_wall h.1]
  exact integral_nonneg fun _ => abs_nonneg _

theorem rough (h : Stress.Fixed.Gap.Compact.ProductControl (XY.freeState betaChi) C)
    (hc : 0 < C) (hu : 0 ≤ U) (hl : 0 ≤ L)
    (w : Word S.card r X Z) (hx : prediction X r ≤ U)
    (hz : prediction (w.read (Fin.succ 0)) (w.radius (Fin.succ 0)) ≤ L)
    (hw : Prices S M (fun i : Fin S.card =>
      prediction (w.read i.succ.succ) (w.radius i.succ.succ))) :
    |w.value| ≤ (price S * (C*M)^S.card) * (C^2*U*L) := by
  rw [w.value_eq]
  have hp (i) := prediction_nonneg (w.finite i) (w.radius i)
  refine (h w.steps w.apart w.finite w.localize).trans ?_
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,w.near,w.size]
  have hf := hw.product (fun i => hp i.succ.succ)
  have hn := Finset.prod_nonneg (s := Finset.univ) (fun i _ => hp (Fin.succ (i:Fin S.card).succ))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hx
    (mul_le_mul hz hf hn hl) (mul_nonneg (hp _) hn) hu) (pow_nonneg hc.le _)).trans_eq ?_
  rw [pow_add,mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion
