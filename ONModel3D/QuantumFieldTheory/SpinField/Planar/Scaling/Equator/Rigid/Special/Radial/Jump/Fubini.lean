module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump.Row
import Mathlib.MeasureTheory.Integral.Prod

/-! Separating the stress time from all letter times justifies exchanging spatial integration on the plate and integration over the trace words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump

open Critical Filter MeasureTheory NonGaussian Set
open Critical.Rotation (Plane)
open NonGaussian.Harmonic.Spectrum (place place_time)
open Axis.Probe (Letter)
open Axis.Purity.Insert (Grid Column)
open Planar.Stress.WardFlux (entry)
open Planar.Stress.WardFlux.Single (Fields)
open Selection.Network.Eliminate.Origin.Cap
open QFTInfra.Foundation QFTInfra.CFT
open scoped Topology ContDiff

variable {n m : ℕ} {Q : FieldLaw 2} {L : Fin n → Letter}
    {d : Fin n → ℝ} {i : Fin n} {s q : ℝ} {y : Fin n → Plane}
    {G : ScalarStressKernel 2 (Fin 2)}

private def bulk (G : ScalarStressKernel 2 (Fin 2)) (Q : FieldLaw 2) (L : Fin n → Letter)
    (q : ℝ) (d : Fin n → ℝ) (s : ℝ) (p : (Fin n → Plane) × ℂ) : ℝ :=
  weight Q L p.1 * (plateAt q p.2 * density G L d s p.1 p.2)

private theorem bulk_integrable (hg : Fields G) (Q : FieldLaw 2) (L : Fin n → Letter)
    (hq : 0 < q) (hd : Function.Injective d) (hs : ∀ i, d i ≠ s) :
    Integrable (bulk G Q L q d s) (volume.prod volume) := by
  rw [← Measure.volume_eq_prod]
  have h : Continuous (bulk G Q L q d s) :=
    ((weight_continuous Q L).comp continuous_fst).mul (((plateAt_smooth q).continuous.comp
      continuous_snd).mul (density_continuous hg L hd hs))
  refine h.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact
      ((pack_compact L).prod (plateAt_compact hq).isCompact) fun p hp => ?_)
  change weight Q L p.1 * (plateAt q p.2 * density G L d s p.1 p.2) ≠ 0 at hp
  exact ⟨mem_pack (left_ne_zero_of_mul hp),subset_tsupport _
    (left_ne_zero_of_mul (right_ne_zero_of_mul hp))⟩

private theorem bulk_left (G : ScalarStressKernel 2 (Fin 2)) (Q : FieldLaw 2)
    (L : Fin n → Letter) (q : ℝ) (d : Fin n → ℝ) (s : ℝ) (y : Fin n → Plane) :
    (∫ z, bulk G Q L q d s (y,z)) = weight Q L y * reading G L q d s y := by
  rw [reading,← integral_const_mul]
  rfl

private theorem bulk_right (G : ScalarStressKernel 2 (Fin 2)) (Q : FieldLaw 2)
    (L : Fin n → Letter) (q : ℝ) (d : Fin n → ℝ) (s : ℝ) (z : ℂ) :
    (∫ y, bulk G Q L q d s (y,z)) = plateAt q z * sheet G Q L d s z := by
  rw [sheet,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ => mul_left_comm _ _ _)

theorem weighted_integrable (hg : Fields G) (Q : FieldLaw 2) (L : Fin n → Letter)
    (hq : 0 < q) (hd : Function.Injective d) (hs : ∀ i, d i ≠ s) :
    Integrable fun y => weight Q L y * reading G L q d s y := by
  simpa only [bulk_left] using (bulk_integrable hg Q L hq hd hs).integral_prod_left

theorem plate_integrable (hg : Fields G) (Q : FieldLaw 2) (L : Fin n → Letter)
    (hq : 0 < q) (hd : Function.Injective d) (hs : ∀ i, d i ≠ s) :
    Integrable fun z => plateAt q z * sheet G Q L d s z := by
  simpa only [bulk_right] using (bulk_integrable hg Q L hq hd hs).integral_prod_right

theorem plate_swap (hg : Fields G) (Q : FieldLaw 2) (L : Fin n → Letter)
    (hq : 0 < q) (hd : Function.Injective d) (hs : ∀ i, d i ≠ s) :
    (∫ y, weight Q L y * reading G L q d s y) =
      ∫ z, plateAt q z * sheet G Q L d s z := by
  simpa only [bulk_left,bulk_right] using integral_integral_swap
    (f := fun y z => bulk G Q L q d s (y,z)) (bulk_integrable hg Q L hq hd hs)

theorem plate_swap_sub (hg : Fields G) (Q : FieldLaw 2) (L : Fin n → Letter)
    (hq : 0 < q) (hd : Function.Injective d) (hs : ∀ i, d i ≠ s)
    {e : Fin n → ℝ} {t : ℝ} (he : Function.Injective e) (ht : ∀ i, e i ≠ t) :
    (∫ y, weight Q L y * (reading G L q d s y - reading G L q e t y)) =
      ∫ z, plateAt q z * (sheet G Q L d s z - sheet G Q L e t z) := by
  simp only [mul_sub]
  rw [integral_sub (weighted_integrable hg Q L hq hd hs) (weighted_integrable hg Q L hq he ht),
    integral_sub (plate_integrable hg Q L hq hd hs) (plate_integrable hg Q L hq he ht),
    plate_swap hg Q L hq hd hs,plate_swap hg Q L hq he ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump
