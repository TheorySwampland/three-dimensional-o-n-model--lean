module

public import ONModel3D.StatisticalMechanics.Cylinder.Cone.Scale
public import ONModel3D.StatisticalMechanics.Cylinder.Cone.Taylor
import Mathlib.Tactic

/-! At the lower end of the shared field window, every bounded family
of Fourier coefficients has a quadratic logarithmic characteristic
function up to a uniform vanishing error. Only its limiting second
moment has to be computed by Fourier inversion. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cone

open MeasureTheory ProbabilityTheory Filter
open Shape (widths Box volume ensemble)
open Excess (lower)
open FixedCenter.Large (prismMap)
open scoped Topology

variable {N : ℕ+} {M : ℕ} [NeZero M] {β ρ m δ v C : ℝ}

theorem approximation (hβ : 0 < β) (hρ : 0 < ρ) (hm : 0 < m) (hC : 0 < C)
    (L : ℕ+) (g : Fin N → Box L M → ℝ)
    (hr : 4 ≤ span N M ρ m δ C L)
    (hg : ∀ i x, |g i x| ≤ size M C L)
    (h₀ : (∫ σ, linear g σ ∂ensemble N L β ρ m M (lower δ L)) = 0) :
    ∃ e : ℂ, ‖e‖ ≤ error N M ρ m δ C L ∧
      (∫ σ, Complex.exp (Complex.I * linear g σ) ∂ensemble N L β ρ m M (lower δ L)) =
      Complex.exp (-((∫ σ, linear g σ ^ 2 ∂ensemble N L β ρ m M (lower δ L) : ℝ) : ℂ)/2 + e) := by
  have hM := NeZero.pos M
  have hL := Shape.width_pos L
  have hh : 0 < Shape.field L ρ m (lower δ L) :=
    div_pos (mul_pos hρ (Excess.lower_pos _ _)) (by positivity)
  have hs : 0 < size M C L :=
    div_pos hC (mul_pos hL (Real.sqrt_pos.mpr (Shape.volume_pos _ hM)))
  have hn := N.pos
  have hd := on_disk hβ.le (prismMap (M * L.val) L.val) hh hs hg
    (b := 0) (by rw [abs_zero]; positivity)
  simp only [sub_zero, Shape.card_period] at hd
  exact taylor hd hr (continuous_linear g) h₀

theorem limit (_hN : 2 ≤ N.val) (hβ : 0 < β) (hρ : 0 < ρ) (hm : 0 < m)
    (hd : δ < 1/32) (hC : 0 < C) (g : ∀ L : ℕ+, Fin N → Box L M → ℝ)
    (hg : ∀ᶠ L in widths, ∀ i x, |g L i x| ≤ C / ((L.val:ℝ) * Real.sqrt (volume L M)))
    (h₀ : ∀ᶠ L in widths, (∫ σ, linear (g L) σ ∂ensemble N L β ρ m M (lower δ L)) = 0)
    (hv : Tendsto (fun L => ∫ σ, linear (g L) σ ^ 2 ∂ensemble N L β ρ m M (lower δ L))
      widths (𝓝 v)) :
    Tendsto (fun L => ∫ σ, Complex.exp (Complex.I * (linear (g L) σ : ℂ))
      ∂ensemble N L β ρ m M (lower δ L)) widths (𝓝 (Complex.exp (-(v:ℂ)/2))) := by
  have hM := NeZero.pos M
  have hr := (span_large N hM hρ hm hC hd).eventually_ge_atTop 4
  choose! e hbound he using fun L => approximation hβ hρ hm hC L (g L) (δ := δ)
  have ht : Tendsto e widths (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (error_small N hM hρ hm hC hd)
    filter_upwards [hr, hg, h₀] with L h₁ h₂ h₃
    exact hbound L h₁ h₂ h₃
  have ha := ((((Complex.continuous_ofReal.tendsto _).comp hv).neg).div_const 2).add ht
  rw [add_zero] at ha
  refine ((Complex.continuous_exp.tendsto _).comp ha).congr' ?_
  filter_upwards [hr, hg, h₀] with L h₁ h₂ h₃
  exact (he L h₁ h₂ h₃).symm

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cone
