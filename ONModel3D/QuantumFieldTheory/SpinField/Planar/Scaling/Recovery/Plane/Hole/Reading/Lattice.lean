module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Region
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A bounded finite digit observable defines a real reading of the
entire physical plane, and a reading of any sample containing its digits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy Finset Filter
open Scaling.Equator.Loop.Time
open Scaling.Equator.Plane (Bit word)
open Scaling.Equator.Plane.Bridge (hit)

structure Reading where
  s : Finset Bit
  f : UniqueCFT.Entropy.Pattern s → ℝ
  le_one : ∀ x, |f x| ≤ 1

namespace Reading

variable (r : Reading)

def value (σ : SpinConfiguration 2) : ℝ := r.f (readPattern r.s (word σ))

def wave (p : Light.Index) (x : UniqueCFT.Entropy.Pattern (Light.Patch.total p)) : ℝ :=
  if hs : r.s ⊆ Light.Patch.total p then r.f (Light.Wave.restrictBits hs x) else 0

theorem abs_wave_le_one (p : Light.Index) (x : UniqueCFT.Entropy.Pattern (Light.Patch.total p)) :
    |r.wave p x| ≤ 1 := by
  unfold wave
  split
  · exact r.le_one _
  · simp

def sq : Reading where
  s := r.s
  f := fun x => r.f x ^ 2
  le_one x := by
    rw [abs_of_nonneg (sq_nonneg (r.f x))]
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (r.le_one x) 2

theorem wave_sq (p : Light.Index) (x : UniqueCFT.Entropy.Pattern (Light.Patch.total p)) :
    r.sq.wave p x = (r.wave p x)^2 := by
  by_cases h : r.s ⊆ Light.Patch.total p <;> simp [wave, sq, h]

theorem value_sq (σ : SpinConfiguration 2) : r.sq.value σ = (r.value σ)^2 :=
  rfl

variable (ν : ProbabilityMeasure (SpinConfiguration 2))

def lattice : Light.Plane.Whole ν :=
  ∑ x : UniqueCFT.Entropy.Pattern r.s, (r.f x : ℂ) • Light.Plane.atom ν x

theorem lattice_ae : ⇑(r.lattice ν).val =ᵐ[ν.toMeasure] fun σ => (r.value σ : ℂ) := by
  have he (x : UniqueCFT.Entropy.Pattern r.s) :
      ⇑((r.f x : ℂ) • (Light.Plane.atom ν x).val) =ᵐ[ν.toMeasure]
        fun σ => (r.f x : ℂ) * (hit x).indicator (fun _ => (1 : ℂ)) σ :=
    (Lp.coeFn_smul _ _).trans ((Light.Plane.atom_ae ν x).mono fun σ hσ => by
      rw [Pi.smul_apply, hσ, smul_eq_mul])
  unfold lattice
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul]
  have hsum := Lp.coeFn_fun_finsetSum univ
    (fun x : UniqueCFT.Entropy.Pattern r.s => (r.f x : ℂ) • (Light.Plane.atom ν x).val)
  filter_upwards [hsum, ae_all_iff.mpr he] with σ hσ hx
  rw [hσ]
  have hEq :
      (∑ x : UniqueCFT.Entropy.Pattern r.s, ((r.f x : ℂ) • (Light.Plane.atom ν x).val) σ) =
        ∑ x : UniqueCFT.Entropy.Pattern r.s, (r.f x : ℂ) * (hit x).indicator (fun _ => 1) σ :=
    sum_congr rfl fun x _ => hx x
  rw [hEq, sum_eq_single (readPattern r.s (word σ))]
  · rw [Set.indicator_of_mem (show σ ∈ hit (readPattern r.s (word σ)) from rfl), mul_one]
    rfl
  · intro x _ hx
    rw [Set.indicator_of_notMem (show σ ∉ hit x from fun h => hx h.symm), mul_zero]
  · simp

theorem norm_lattice_le_one : ‖r.lattice ν‖ ≤ 1 := by
  change ‖(r.lattice ν).val‖ ≤ 1
  have h : ∀ᵐ σ ∂ν.toMeasure, ‖(r.lattice ν).val σ‖ ≤ (1:ℝ) :=
    (r.lattice_ae ν).mono fun σ he => by
      rw [he, Complex.norm_real, Real.norm_eq_abs]
      exact r.le_one _
  have he := Lp.norm_le_of_ae_bound zero_le_one h
  simpa [measureUnivNNReal] using he

theorem norm_sub_lattice_sq (t : Reading) :
    ‖r.lattice ν - t.lattice ν‖^2 = ∫ σ, (r.value σ - t.value σ)^2 ∂ν.toMeasure := by
  let g := (r.lattice ν).val - (t.lattice ν).val
  have hg : ⇑g =ᵐ[ν.toMeasure] fun σ => ((r.value σ - t.value σ : ℝ) : ℂ) := by
    filter_upwards [Lp.coeFn_sub (r.lattice ν).val (t.lattice ν).val,
      r.lattice_ae ν, t.lattice_ae ν] with σ h h₁ h₂
    rw [h, Pi.sub_apply, h₁, h₂, Complex.ofReal_sub]
  have he :
      (∫ σ, inner ℂ (g σ) (g σ) ∂ν.toMeasure) =
        ((∫ σ, (r.value σ - t.value σ)^2 ∂ν.toMeasure : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal (μ := ν.toMeasure)
      (f := fun σ => (r.value σ - t.value σ)^2)]
    refine integral_congr_ae (hg.mono fun σ h => ?_)
    change inner ℂ (g σ) (g σ) = (((r.value σ - t.value σ)^2 : ℝ) : ℂ)
    change g σ = ((r.value σ - t.value σ : ℝ) : ℂ) at h
    rw [h, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, pow_two]
  change ‖g‖^2 = _
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, he]
  rfl

end Reading
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole
end
