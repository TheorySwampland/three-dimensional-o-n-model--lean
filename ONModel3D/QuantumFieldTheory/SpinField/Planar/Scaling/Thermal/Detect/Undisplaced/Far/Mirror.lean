module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Far.Pins
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Far.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Far.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input

/-! Reflected differences of two spins for rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Pulse.Far

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Pulse
open Stress.Fixed.Construction.Mesh.Root.Pulse.Far

section

variable {β : ℝ}

open MeasureTheory Filter ProbabilityTheory
open Critical NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

variable (β) in
def Estimate (ν : Grid.Law) (C : ℝ) (H : ℕ) : Prop :=
  ∀ (Λ S : Finset Site) (x z : Site) (r : ℕ), 1 ≤ r → r ≤ H → move x (box (5*r)) ⊆ Λ →
    ‖x-z‖ ≤ (r:ℝ)/32 → Disjoint S (move x (box (r-1))) →
    ∀ (I : Type) [Fintype I] (g : I → Observable), (∀ i, Continuous (g i)) →
      (∀ i, DependsOn (g i) (↑(move x (box (r-1))) : Set Site)ᶜ) →
      ∀ j : Fin 2,
        Far.gain (law β Λ) S g (Far.field x j) ≤ C * (boxSum ν r / (r:ℝ)^3) ∧
        Far.gain (law β Λ) S g (Far.field x j - Far.field z j) ≤
          C * (boxSum ν r / (r:ℝ)^3) * (‖x-z‖ / r)

end

section

variable {β : ℝ}

open MeasureTheory Filter ProbabilityTheory
open Critical NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

open QFTInfra.LatticeMaximalCorrelation (axisReflection exists_dist_eq_coord)
open Shell (mirror)

variable {ν : Grid.Law} {r s l : ℕ} {u : Site}

theorem price_mono (hν : Row β ν) : Monotone (Far.price ν) := by
  intro a b h
  exact Real.sqrt_le_sqrt (mul_le_mul (Nat.cast_le.mpr h) (hν.boxSum_mono h)
    (hν.boxSum_pos a).le (Nat.cast_nonneg _))

theorem spin_mirror (hν : Row β ν) (hs : 2 ≤ s) (j : Fin 2) :
    Shell.mirror ν (Far.field 0 j) (s/2) ≤ constant * unit ν s := by
  let y := axisReflection 2 (2 * (↑(s/2:ℕ) : ℤ)) (0:Site)
  have hy : (s:ℝ) ≤ ((2:ℕ):ℝ) * ‖y‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm y 2) (Nat.cast_nonneg _))
    simp only [y, axisReflection, Function.update_self, Pi.zero_apply, sub_zero,
      Int.norm_eq_abs, ← Int.cast_abs]
    exact_mod_cast (show (s:ℤ) ≤ 2 * |2 * (↑(s/2:ℕ) : ℤ)| by
      rw [abs_of_nonneg (by positivity)]
      omega)
  have hb := hν.twoPoint_le_density (by omega : 0 < s) (by decide : 0 < 2) hy
  have he := (hν.signed).2.1.coordinate_pair
    hν.reflected.stationary j 0 y
  rw [sub_zero,show ((2 : ℕ+) : ℝ) = 2 by norm_num] at he
  change Real.sqrt (∫ σ, (σ 0).val j * (σ y).val j ∂ν.toMeasure) ≤ _
  rw [he,constant,unit,← Real.sqrt_mul (by have := pointDecayConstant_pos; positivity)]
  refine Real.sqrt_le_sqrt (le_trans ?_ (by simpa only [Nat.cast_ofNat] using hb))
  exact div_le_self (hν.twoPoint_nonneg y) one_le_two

/-- With the full displacement in the mirror estimate the initial
support radius may be chosen proportional to its length. -/
theorem difference_mirror (hν : Row β ν)
    (hu : u ∈ box l) (hl : 8*l ≤ s) (hs : 2 ≤ s) (hr : s ≤ r) (j : Fin 2) :
    (s:ℝ)^3 * Shell.mirror ν (Far.field 0 j - Far.field u j) s ≤ slope * l * Far.price ν r := by
  have hd := Displacement.change_le hν (field_support ν j) (by omega) hl (by omega) hu
  have ht : QFTInfra.LatticeMaximalCorrelation.shift u (Far.field 0 j) = Far.field u j := by
    funext σ
    change (σ (u+0)).val j = (σ u).val j
    rw [add_zero]
  have hn := Shell.mirror_smul ν (Far.field u j - Far.field 0 j) (-1) s
  rw [neg_one_smul,neg_sub,abs_neg,abs_one,one_mul] at hn
  rw [ht] at hd
  have hk := Displacement.rate_pos
  rw [hn]
  refine (mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left (spin_mirror hν hs j)
    (by positivity))) (by positivity)).trans ?_
  have hp := slope_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (price_mono hν hr)
    (show 0 ≤ slope * (l:ℝ) by positivity))
  rw [price_eq ν (by omega : 1 ≤ s),show Far.slope = 3 * Displacement.rate * constant from rfl]
  have hsp : 0 < (s:ℝ) := by positivity
  exact le_of_eq (by field_simp)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Pulse.Far
end
