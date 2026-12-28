module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Word
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut

/-! The external dipole that generates the retained heat response.
Its two sites and reference denominator are kept fixed when the dose
is increased. The magnetic units in all rows are the critical units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Critical Collision Filter MeasureTheory Set NonGaussian
open StatisticalMechanics.PhaseDiagram
open NonGaussian.Bridge.Arm (readCharge readCharge_inv freeState_dipole)
open QFTInfra.Foundation (Point)
open Stress (position)
open Reheat (kernel profile)
open scoped Topology

def outerWord (a : Spacing) (u : Kernel.Position) : XY.Charge Site :=
  Kernel.word (Collision.cell a u.1, Collision.cell a u.2)

def outerUnit (z : UnitFn) (b : ℝ) (a : Spacing) : ℝ := (z a).val ^ 2 / b

variable {ν : State} {S : LatticeFamily} {p : RealTest} {t : ℝ} {ℓ : ℕ → ℕ}
    {P Q : FieldLaw 2} {U : ℝ → FieldLaw 2} {u : Kernel.Position}

theorem tendsto_outer {b : ℝ} {a : ℕ → Spacing} {β : ℕ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a) (hb : ∀ᶠ i in atTop, β i ∈ Set.Ioc 0 betaChi)
    (h : HasFieldLimit atTop (fun i => law (XY.freeState (β i)) S (probeUnit ν S p) (a i)) P)
    (hu : u.1 ≠ u.2) :
    Tendsto (fun i => outerUnit (probeUnit ν S p) b (a i) *
      readCharge (XY.freeState (β i)) (outerWord (a i) u))
      atTop (𝓝 (kernel P (u.1 - u.2) / b)) := by
  let d (i : ℕ) := Collision.cell (a i) u.1 - Collision.cell (a i) u.2
  have hx (x : Point 2) : Tendsto (fun i => position (a i) (Collision.cell (a i) x))
      atTop (𝓝 x) := (tendsto_rounded _).comp (Ratio.tendsto_atBot_of_vanishing ha)
  have hd : Tendsto (fun i => position (a i) (d i)) atTop (𝓝 (u.1-u.2)) := by
    refine ((hx u.1).sub (hx u.2)).congr fun i => ?_
    funext j
    simp only [d,position,Pi.sub_apply,Int.cast_sub,mul_sub]
  refine ((Reheat.tendsto_kernel hν hS hp ha hb h (sub_ne_zero.mpr hu) hd).div_const b).congr' ?_
  filter_upwards [hb] with i hi
  rw [outerUnit, div_mul_eq_mul_div, outerWord, ← readCharge_inv, Kernel.word, inv_div,
    freeState_dipole hi.1.le]

/-- The unmarked column of the one-sided budget follows from a
family of field limits on one realization. -/
theorem dipole_realization (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hl : StrictMono ℓ) (hℓ : ∀ i, 0 < ℓ i)
    (hT : Tendsto (Unit.T ν) atTop atTop) (ht : 0 ≤ t)
    (h : ∀ w : ℝ, 0 ≤ w → HasFieldLimit atTop
      (fun i => law (Reheat.row (Unit.T ν) (t+w) (ℓ i)) S
        (probeUnit ν S p) (reciprocal (ℓ i) (hℓ i))) (U w))
    (hu : u.1 ≠ u.2) {b : ℝ} (hb : 0 < b) :
    DoseLimit betaChi t (Unit.T ν ∘ ℓ)
      (fun i => outerUnit (probeUnit ν S p) b (reciprocal (ℓ i) (hℓ i)))
      (fun i => outerWord (reciprocal (ℓ i) (hℓ i)) u)
      (fun w => kernel (U w) (u.1 - u.2) / b) := by
  refine ⟨NonGaussian.Threshold.betaChi_pos, hT.comp hl.tendsto_atTop,
    Eventually.of_forall fun _ => div_nonneg (sq_nonneg _) hb.le, fun w hw => ?_⟩
  have hβ := (Reheat.eventually_band hT (add_nonneg ht hw) hl.tendsto_atTop).mono fun _ h' =>
    Length.in_band h'
  exact tendsto_outer hν hS hp (vanishing_reciprocal hl hℓ) hβ (h w hw) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
