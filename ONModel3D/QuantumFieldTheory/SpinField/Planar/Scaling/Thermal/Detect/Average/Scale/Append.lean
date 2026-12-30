module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Remaining
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Append
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Saving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp

/-! Append a block to a fixed read prefix, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

section

variable {β : ℝ}

open Finset StatisticalMechanics MeasureTheory Scale
open Budget.Geometry (location)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N) {U : Finset Site} {c : Site}

/-- Charge attached to a trial at the first failed level. -/
def weight (i : ℕ) :=
  exitMass t.α (step t.J) (Q ν t.r N) (D ν t.r N) N i *
    trialWeight ν t.r N t.α (step t.J) (t.height i)^2

def pending (S : Finset ↥(t.B U)) (x : Site) (ω : t.Ω U) :=
  ∑ i ∈ range t.f, t.weight i *
    ((∑ b ∈ S, windowMass (Geometry.location t.r ω b) (t.length i) x) / (S.card:ℝ))

theorem weight_nonneg {i : ℕ} (hi : i < t.f) : 0 ≤ t.weight i :=
  mul_nonneg (t.stop.exit_pos t.resolution.large hi).le (sq_nonneg _)

theorem moment_nonneg : 0 ≤ moment ν t.r N t.α (step t.J) t.f :=
  sum_nonneg fun _ hi => t.weight_nonneg (mem_range.mp hi)

theorem block_cube (hu : U ⊆ move c (box (2*R))) (hn : 343 ≤ N) :
    ((t.B U).card:ℝ) ≤ N^3 := by
  have hd := t.size.upper
  refine (t.size.candidates hu).trans ?_
  have he : N^t.δ ≤ N^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le t.size.one (by linarith only [hd])
  rw [pow_succ' N 2]
  exact mul_le_mul hn he (Real.rpow_nonneg t.size.base.le _) t.size.base.le

theorem pending_le {S : Finset ↥(t.B U)} {H : t.Ω U → ℝ}
    (hh : Unseen t.k S H) (hp : ∀ ω, 0 ≤ H ω) (x : Site) :
    (∫ ω, H ω * t.pending S x ω ∂(t.law U).toMeasure) ≤
      (∫ ω, H ω ∂(t.law U).toMeasure) *
        (512000 * N^t.δ / ((S.card:ℝ) * R^3) * moment ν t.r N t.α (step t.J) t.f) := by
  change _ ≤ _ * (_ * ∑ i ∈ range t.f, t.weight i)
  simp_rw [pending,mul_sum]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  have hw := coverage_unseen t.size (t.radii hi').1 hh hp x
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hw (t.weight_nonneg hi')).trans_eq ?_)
  · rw [← integral_const_mul]
    exact le_of_eq (integral_congr_ae (ae_of_all _ fun ω => mul_left_comm _ _ _))
  · change t.weight i * ((∫ ω, H ω ∂(t.law U).toMeasure) *
      (512000 * N^t.δ / ((S.card:ℝ) * R^3))) = _
    ring

end

section

variable {β : ℝ}

open Finset MeasureTheory Scale
open Trial.Magnetic (Tag)
open Budget.Geometry (location)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N) {U V : Finset Site}
    {F : Finset Trial.Magnetic.Tag → ℝ} {E A : ℝ}

def readPrice (U : Finset Site) (F : Finset Trial.Magnetic.Tag → ℝ) (S : Finset ↥(t.B U)) :=
  ∫ ω, ∫ z, F (t.record U ω z S) ∂t.exits U ∂(t.law U).toMeasure

namespace MagneticPrice
open Scaling.Equator.Window.Ramp.Budget.Plan.Grid.MagneticPrice

variable {t} (p : t.MagneticPrice U V F E A)

def fee (S : Finset ↥(t.B U)) (ω : t.Ω U) (z : t.Stops U) (b : ↥(t.B U)) :=
  ∑ i ∈ range t.f, t.weight i *
    ∑ x ∈ V, p.H (t.record U ω z S) x * windowMass (Geometry.location t.r ω b) (t.length i) x

variable {S : Finset ↥(t.B U)} {b : ↥(t.B U)}

theorem one_exit (hb : b ∉ S) (ω : t.Ω U) (z : t.Stops U) :
    (∫ j, F (t.record U ω (Function.update z b j) (insert b S)) ∂t.firstExit.toMeasure) ≤
      F (t.record U ω z S) + E + p.fee S ω z b := by
  let L := t.record U ω z S
  let g (i : ℕ) := if i < t.f then (t.tag U ω b i).2.2^2 *
    ∑ x ∈ V, p.H L x * windowMass (Geometry.location t.r ω b) (t.length i) x else 0
  have h (j : t.StopIndex) : F (t.record U ω (Function.update z b j) (insert b S)) ≤
      F L + E + g j.val := by
    rw [t.record_insert hb]
    unfold g
    split
    · exact p.single L (p.record_inside ω z S) ω b _ ‹_› (t.tag_fresh hb)
    · rw [add_zero]
      exact le_add_of_nonneg_right p.error
  refine (integral_mono Integrable.of_finite Integrable.of_finite h).trans_eq ?_
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const,probReal_univ,
    one_smul,t.firstExit_average g,show g t.f = 0 from ite_eq_right (lt_irrefl _),mul_zero,
    add_zero]
  refine congrArg (F L + E + ·) (sum_congr rfl fun i hi => ?_)
  unfold g
  rw [stopWeight,ite_eq_left (mem_range.mp hi),ite_eq_left (mem_range.mp hi),← mul_assoc]
  rfl

theorem append (hb : b ∉ S) :
    t.readPrice U F (insert b S) ≤ t.readPrice U F S + E +
      ∫ ω, ∫ z, p.fee S ω z b ∂t.exits U ∂(t.law U).toMeasure := by
  have h (ω : t.Ω U) :
      (∫ z, F (t.record U ω z (insert b S)) ∂t.exits U) ≤
        (∫ z, F (t.record U ω z S) ∂t.exits U) + E + ∫ z, p.fee S ω z b ∂t.exits U := by
    rw [← t.redraw_exit b (fun z => F (t.record U ω z (insert b S)))]
    refine (integral_mono Integrable.of_finite Integrable.of_finite
      (fun z => p.one_exit hb ω z)).trans_eq ?_
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite,integral_const,probReal_univ,one_smul]
  refine (integral_mono Integrable.of_finite Integrable.of_finite h).trans_eq ?_
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,integral_const,probReal_univ,one_smul]
  rfl

end MagneticPrice

end

section

variable {β : ℝ}

open Finset StatisticalMechanics MeasureTheory Scale Filter
open Trial.Magnetic (Tag)
open scoped ENNReal

namespace MagneticPrice
open Scaling.Equator.Window.Ramp.Budget.Plan.Grid.MagneticPrice

variable {ν : State} {R : ℕ} {N : ℝ} {t : Grid β ν R N} {U V : Finset Site}
    {F : Finset Trial.Magnetic.Tag → ℝ} {E A : ℝ} (p : t.MagneticPrice U V F E A)
    {c : Site} {B Z C κ : ℝ}

include p

theorem cost (hu : U ⊆ move c (box (2*R))) (hn : 343 ≤ N)
    (hF : F ∅ = 0) (hB : 0 ≤ B) (hZ : 1 ≤ Z) (he : E ≤ B / N^4) (ha : A ≤ B * Z) :
    F ∅ + (t.B U).card * E + 512000 * A *
      ((1 + 18/epsilon t.α) * t.J * t.C * N^(-epsilon t.α/2)) ≤
        B * magneticConstant t.α t.C t.J * N^(-epsilon t.α/2) * Z := by
  have hp := t.size.base
  have hC := t.resolution.growth.constant_pos
  have hs := epsilon_pos t.stop.pos
  have h₁ : ((t.B U).card:ℝ) * E ≤ B * Z * N^(-epsilon t.α/2) := by
    refine (mul_le_mul (t.block_cube hu hn) he p.error (by positivity)).trans ?_
    rw [show N^3 * (B / N^4) = B * N^(-(1:ℝ)) by
      rw [Real.rpow_neg_one]; field_simp]
    exact mul_le_mul (le_mul_of_one_le_right hB hZ) (Real.rpow_le_rpow_of_exponent_le
      t.size.one (by linarith only [epsilon_le t.stop.pos t.stop.small,t.stop.small]))
      (by positivity) (mul_nonneg hB (zero_le_one.trans hZ))
  rw [hF,zero_add]
  refine (add_le_add h₁ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 512000))
    (by positivity))).trans_eq ?_
  unfold magneticConstant
  ring

theorem paid (hu : U ⊆ move c (box (2*R))) (hn : 343 ≤ N)
    (hF : F ∅ = 0) (hB : 0 ≤ B) (hZ : 1 ≤ Z) (he : E ≤ B / N^4) (ha : A ≤ B * Z)
    (hc : 1 ≤ C) (hk : 8 * κ ≤ epsilon t.α)
    (hr : 4 * B * magneticConstant t.α t.C t.J ≤ N^(epsilon t.α/4)) :
    F ∅ + (t.B U).card * E + 512000 * A *
      ((1 + 18/epsilon t.α) * t.J * t.C * N^(-epsilon t.α/2)) ≤ C / (N^κ)^2 * Z / 4 := by
  have hp := t.size.base
  refine (p.cost hu hn hF hB hZ he ha).trans ?_
  rw [le_div_iff₀ (by norm_num),mul_right_comm _ Z]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hZ)
  rw [mul_comm _ (4:ℝ),← mul_assoc,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hr (by positivity)).trans ?_
  rw [← Real.rpow_add hp,le_div_iff₀' (by positivity)]
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
  exact (Real.rpow_le_one_of_one_le_of_nonpos t.size.one (by push_cast; linarith only [hk])).trans hc

end MagneticPrice

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
end
