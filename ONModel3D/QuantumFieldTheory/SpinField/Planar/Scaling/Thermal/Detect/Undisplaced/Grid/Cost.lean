module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Row

/-! The cost of a root and the average over the cubic group. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Grid

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Grid

section

variable {β : ℝ}

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

variable {I : Type} [Fintype I] {T : Table I} {ν : Law} {r : ℕ} {a B M L : ℝ}

private theorem cost_sq (I : Type) [Fintype I] {t : ℝ} (ht : 0 ≤ t) :
    factor a B M I ^ 2 * (1 + Fintype.card (I × Fin 2) * t +
      Fintype.card (I × Fin 2) * noiseMoment) ≤ cost a B M I t ^ 2 := by
  rw [cost, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hn := noiseMoment_nonneg
  have hd := one_le_dimension I
  have hx : 1 ≤ dimension I * (1 + t + noiseMoment) :=
    one_le_mul_of_one_le_of_one_le hd (by linarith)
  refine le_trans ?_ (le_self_pow₀ hx (by decide : 2 ≠ 0))
  unfold dimension
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (I × Fin 2))]

namespace Regular
open Stress.Fixed.Construction.Mesh.Grid.Regular

theorem root_le (h : Regular β ν r a B T) (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hL : ∀ u σ, |T.signal u σ| ≤ L) (c : Part) (σ : SpinConfiguration 2) :
    |root ν M c T σ| ≤ cost a B M I (L ^ 12) := by
  refine (sq_le_sq₀ (abs_nonneg _) (cost_nonneg ha hB hM I (by positivity))).mp ?_
  rw [sq_abs]
  exact (h.root_sq ha hB hM c σ).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl (twelfth_le (fun u => hL u σ))) le_rfl)
    (sq_nonneg _)).trans (cost_sq I (by positivity)))

theorem controlled_root (h : Regular β ν r a B T) (ha : 0 < a) (hB : 1 ≤ B)
    (hM : 1 ≤ M) (hL : ∀ u σ, |T.signal u σ| ≤ L) (c : Part) :
    Controlled β ν r (cost a B M I (signalMoment a B)) (root ν M c T) := by
  have hb : IsBoundedObservable (root ν M c T) :=
    ⟨h.measurable_root M c, _, h.root_le ha hB hM hL c⟩
  have ht := (signalMoment_pos ha hB).le
  refine ⟨cost_nonneg ha hB hM I ht, hb, h.support_root M c, fun μ hμ => ?_⟩
  obtain ⟨hi, he⟩ := h.signal_twelfth ha hμ
  let N := Fintype.card (I × Fin 2) * noiseMoment
  have hs : Integrable (fun σ => 1 + twelfth (fun u => T.signal u σ)) μ.toMeasure :=
    (integrable_const _).add hi
  have hd := hs.add (integrable_const N)
  refine (integral_mono ((bounded_sq hb).integrable μ)
    (hd.const_mul (factor a B M I ^ 2)) (h.root_sq ha hB hM c)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add hs (integrable_const N),
    integral_add (integrable_const (1 : ℝ)) hi]
  simp only [integral_const, probReal_univ, one_smul]
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl he) le_rfl)
    (sq_nonneg _)).trans (cost_sq I ht)

end Regular

end

section

variable {β : ℝ}

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open QFTInfra.Foundation Matrix
open scoped InnerProductSpace

namespace Cube
open Stress.Fixed.Construction.Mesh.Grid.Cube

variable (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)

theorem spin_preserving {ν : Law} (hν : Row β ν) :
    MeasurePreserving (spin π s) ν.toMeasure ν.toMeasure :=
  hν.reflected.cubic π _ (direction_unit s)

end Cube

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Grid
end
