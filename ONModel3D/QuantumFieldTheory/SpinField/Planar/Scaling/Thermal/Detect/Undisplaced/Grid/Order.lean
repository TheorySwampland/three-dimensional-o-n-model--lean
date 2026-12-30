module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.SignalMoment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Root

/-! Moments of the centered root of a regular table. -/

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

open scoped ENNReal

variable {I : Type} [Fintype I] {T : Table I} {ν μ : Law}
    {r p : ℕ} {a B M : ℝ}

namespace Regular
open Stress.Fixed.Construction.Mesh.Grid.Regular

theorem root_majorant (hT : Regular β ν r a B T)
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M) (c : Part) (σ : SpinConfiguration 2) :
    ‖root ν M c T σ‖ ≤ factor a B M I *
      (1 + Fintype.card (I × Fin 2) * noiseMoment + twelfth (fun u => T.signal u σ)) := by
  let x := fun u => T.signal u σ
  let d := (Fintype.card (I × Fin 2) : ℝ) * noiseMoment
  have hd : 0 ≤ d := mul_nonneg (Nat.cast_nonneg _) noiseMoment_nonneg
  have hy : 1 ≤ 1 + d + twelfth x :=
    le_add_of_le_of_nonneg (le_add_of_nonneg_right hd) (twelfth_nonneg x)
  have hf := factor_nonneg ha hB hM I
  rw [Real.norm_eq_abs]
  refine (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hf (zero_le_one.trans hy))).mp ?_
  rw [sq_abs, mul_pow]
  refine (hT.root_sq ha hB hM c σ).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [add_right_comm]
  exact le_self_pow₀ hy (by decide : 2 ≠ 0)

theorem lp_of_majorant (hT : Regular β ν r a B T)
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M) (hp : 1 ≤ p) (hμ : Input β ν r μ)
    {D : ℝ} (hD : 0 ≤ D) {X : Observable} (hm : Measurable X)
    (he : ∀ σ, ‖X σ‖ ≤ D * factor a B M I *
      (1 + Fintype.card (I × Fin 2) * noiseMoment + twelfth (fun u => T.signal u σ))) :
    MemLp X p μ.toMeasure ∧ lpNorm X p μ.toMeasure ≤ D * cost a B M I (powerPrice a B p) := by
  let d := (Fintype.card (I × Fin 2) : ℝ)
  let Y := fun _ : SpinConfiguration 2 => 1 + d * noiseMoment
  have hc : MemLp Y p μ.toMeasure := memLp_const _
  have hn : 0 ≤ d := Nat.cast_nonneg _
  have h₀ : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hnoise := noiseMoment_nonneg
  have hb : lpNorm Y p μ.toMeasure = 1 + d * noiseMoment := by
    rw [lpNorm_const' h₀ (by simp), Real.norm_eq_abs, abs_of_nonneg (by positivity),
      probReal_univ, Real.one_rpow, mul_one]
  obtain ⟨hY, hY'⟩ := hT.twelfth_lp ha hp hμ
  have hi := (hc.add hY).const_smul (D * factor a B M I)
  refine ⟨hi.mono' hm.aestronglyMeasurable (.of_forall he),
    (lpNorm_mono_real hi he).trans ?_⟩
  rw [lpNorm_const_smul, show ∀ x : ℝ, (↑‖x‖₊ : ℝ) = ‖x‖ from fun _ => rfl,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hD (factor_nonneg ha hB hM I)), cost,
    ← mul_assoc D (factor a B M I)]
  refine mul_le_mul_of_nonneg_left ((lpNorm_add_le hc
    (by exact_mod_cast hp : 1 ≤ (p : ℝ≥0∞))).trans ?_) (mul_nonneg hD (factor_nonneg ha hB hM I))
  rw [hb]
  have ht := powerPrice_nonneg ha hB p
  change 1 + d * noiseMoment + _ ≤ (1 + d) * _
  refine (add_le_add le_rfl hY').trans ?_
  change 1 + d * noiseMoment + d * _ ≤ _
  linarith

theorem root_lp (hT : Regular β ν r a B T)
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hp : 1 ≤ p) (hμ : Input β ν r μ) (c : Part) :
    MemLp (root ν M c T) p μ.toMeasure ∧
      lpNorm (root ν M c T) p μ.toMeasure ≤ cost a B M I (powerPrice a B p) := by
  have he := hT.lp_of_majorant ha hB hM hp hμ zero_le_one (hT.measurable_root M c)
    (by rw [one_mul]; exact hT.root_majorant ha hB hM c)
  rwa [one_mul] at he

end Regular

end

section

variable {β : ℝ}

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open scoped ENNReal

variable {I : Type} [Fintype I] {T : Table I} {ν μ : Law}
    {r p : ℕ} {a B M : ℝ}

theorem Regular.centered_lp (hT : Regular β ν r a B T)
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hp : 1 ≤ p) (hμ : Input β ν r μ) (c : Part) :
    MemLp (centered ν (root ν M c T)) p μ.toMeasure ∧
      lpNorm (centered ν (root ν M c T)) p μ.toMeasure ≤
        2 * cost a B M I (powerPrice a B p) :=
  centered_lp_of hp (hT.root_lp ha hB hM hp (Or.inl rfl) c) (hT.root_lp ha hB hM hp hμ c)

end

section

variable {β : ℝ}

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open scoped ENNReal

variable {I : Type} [Fintype I] {T : Table I} {ν μ : Law}
    {r p : ℕ} {a B D M : ℝ}

theorem Regular.centered_bound (hT : Regular β ν r a B T)
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M) (hD : dimension I ≤ D * M ^ 3)
    (hp : 1 ≤ p) (hμ : Input β ν r μ) (c : Part) :
    MemLp (centered ν (root ν M c T)) p μ.toMeasure ∧
      lpNorm (centered ν (root ν M c T)) p μ.toMeasure ≤ momentPrice a B D p * M ^ 24 := by
  obtain ⟨hr, he⟩ := hT.centered_lp ha hB hM hp hμ c
  exact ⟨hr, he.trans (cost_poly ha hB hM hD p)⟩

end

section

variable {β : ℝ}

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

variable {I : Type} [Fintype I] {ν μ : Law} {r : ℕ} {T : Table I} {a B : ℝ}

private theorem pow_bound {X : Observable} (h : Posterior.Controlled μ a B X) (ha : 0 < a) :
    Integrable (fun σ => X σ ^ 12) μ.toMeasure ∧
      (∫ σ, X σ ^ 12 ∂μ.toMeasure) ≤ signalMoment a B := by
  let f := fun σ => Real.exp (a * X σ ^ 2)
  have he (σ) : X σ ^ 12 ≤ (Nat.factorial 6 : ℝ) * f σ / a ^ 6 := by
    have hh := Real.pow_div_factorial_le_exp (a * X σ ^ 2) (by positivity) 6
    rw [div_le_iff₀ (by positivity), mul_pow, ← pow_mul] at hh
    rw [le_div_iff₀ (by positivity), mul_comm, mul_comm (Nat.factorial 6 : ℝ)]
    exact hh
  have hi := (h.integrable_exp.const_mul (Nat.factorial 6 : ℝ)).div_const (a ^ 6)
  have hq := hi.mono_nonneg (f := fun σ => X σ ^ 12)
    (h.measurable.pow_const 12).aestronglyMeasurable (.of_forall fun _ => by positivity)
    (.of_forall he)
  refine ⟨hq, (integral_mono hq hi he).trans ?_⟩
  rw [integral_div, integral_const_mul]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.exp (Nat.cast_nonneg _)) (by positivity)

theorem Regular.signal_twelfth (h : Regular β ν r a B T) (ha : 0 < a) (hμ : Input β ν r μ) :
    Integrable (fun σ => twelfth (fun u => T.signal u σ)) μ.toMeasure ∧
      (∫ σ, twelfth (fun u => T.signal u σ) ∂μ.toMeasure) ≤
        Fintype.card (I × Fin 2) * signalMoment a B := by
  have hx (u) := pow_bound (h.signal μ hμ u) ha
  refine ⟨integrable_finsetSum _ (fun u _ => (hx u).1), ?_⟩
  unfold twelfth
  rw [integral_finsetSum _ (fun u _ => (hx u).1)]
  refine (Finset.sum_le_sum (s := Finset.univ) fun u _ => (hx u).2).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Grid
end
