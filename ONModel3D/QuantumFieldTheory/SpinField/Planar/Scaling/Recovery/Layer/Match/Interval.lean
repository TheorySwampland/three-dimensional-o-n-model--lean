module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Marker
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Magnetic
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! An amplitude interval independent of the wall location and both
radii. First choose the marker frequency and only then the tolerance
on the initial letter law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match

open MeasureTheory StatisticalMechanics
open FixedCenter.Large.Cylinder (sq_integral_mul_le)
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay
local notation "Ω" => SpinConfiguration 2

variable {ε t c d M H K δ ρ β : ℝ}

theorem marker_parameters (hε : 0 < ε) (hc : 0 < c) (hk : 0 < K) (hm : 0 ≤ M) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ∃ δ : ℝ, 0 < δ ∧ K * (δ + 2*ε*t^2*M) ≤ ε*t*c/2 := by
  refine ⟨c/(8*K*(M+1)),by positivity,?_⟩
  intro u hu hlu
  refine ⟨ε*u*c/(4*K),by positivity,?_⟩
  rw [le_div_iff₀ (by positivity)] at hlu
  have he : K * (ε*u*c/(4*K)) = ε*u*c/4 := by field_simp
  rw [mul_add,he]
  linarith only [mul_le_mul_of_nonneg_left hlu (show 0 ≤ ε*u by positivity),
    show 0 ≤ ε*K*u^2 by positivity]

private theorem interval {x y : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hH : 0 < H) (hk : 0 < K) (hρ : 0 < ρ)
    (hx : c*ρ ≤ x) (hx' : x ≤ K*ρ) (hy : d*ρ ≤ y) (hy' : y ≤ K*ρ*H) :
    x / y ∈ Set.Icc (c/(K*H)) (K/d) := by
  have hp := (mul_pos hd hρ).trans_le hy
  constructor
  · rw [div_le_div_iff₀ (mul_pos hk hH) hp]
    linarith only [mul_le_mul_of_nonneg_left hy' hc.le,
      mul_le_mul_of_nonneg_right hx (mul_pos hk hH).le]
  · rw [div_le_div_iff₀ hp hd]
    linarith only [mul_le_mul_of_nonneg_right hx' hd.le,mul_le_mul_of_nonneg_left hy hk.le]

variable {μ : ProbabilityMeasure Ω} {A D : Finset Site} {F G V : Fin 2 → Ω → ℝ}

theorem ratio_interval (hμ : ResamplesWindow β A μ) (hA : A ⊆ D)
    (hf : VectorTest A F) (hg : VectorTest A G) (hv : VectorTest A V)
    (hw : ∀ x, |wire β μ D A x 0| ≤ K*ρ)
    (hk : 0 < K) (hρ : 0 < ρ) (hε : 0 < ε) (ht : 0 < t)
    (hc : 0 < c) (hd : 0 < d) (hH : 0 < H)
    (h₁ : c*ρ ≤ response β D V) (hg₁ : d*ρ ≤ response β D G)
    (h₂ : (∫ σ, V 0 σ ^ 2 ∂μ.toMeasure) ≤ M)
    (hg₂ : (∫ σ, G 0 σ ^ 2 ∂μ.toMeasure) ≤ H^2)
    (hb : ∀ σ, |F 0 σ| ≤ 1)
    (he : (∫ σ, |F 0 σ - ε * Real.sin (t * V 0 σ)| ∂μ.toMeasure) ≤ δ)
    (hs : K * (δ + 2*ε*t^2*M) ≤ ε*t*c/2) :
    ratio β D F G ∈ Set.Icc ((ε*t*c/2)/(K*H)) (K/d) := by
  have hm : (∫ σ, |F 0 σ| ∂μ.toMeasure) ≤ 1 :=
    (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      (integrable_const (1:ℝ)) (ae_of_all _ hb)).trans_eq (by simp)
  have hu : (∫ σ, |G 0 σ| ∂μ.toMeasure) ≤ H := by
    apply le_of_sq_le_sq _ hH.le
    refine le_trans ?_ hg₂
    simpa only [mul_one,one_pow,integral_const,probReal_univ,one_smul,sq_abs] using
      sq_integral_mul_le (ρ := μ.toMeasure) (hg.continuous 0).abs (continuous_const (y := (1:ℝ)))
  refine interval (by positivity) hd hH hk hρ
    (marker_lower hμ hA hf hv hw hk.le hρ.le hε.le ht.le h₁ h₂ he hs)
    ?_ hg₁ ((le_abs_self _).trans (first_upper hμ hA hg hw (by positivity) hu))
  exact (le_abs_self _).trans ((first_upper hμ hA hf hw (by positivity) hm).trans_eq (mul_one _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match
end
