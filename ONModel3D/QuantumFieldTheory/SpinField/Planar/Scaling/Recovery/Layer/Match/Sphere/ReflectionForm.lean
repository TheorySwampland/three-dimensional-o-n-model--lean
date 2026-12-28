module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Quadratic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Law.Truncation

/-! Extend radial reflection positivity to square-integrable
continuous readouts by clipping the readout alone. Its transformed
windows therefore use exactly the same clipping. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere

open MeasureTheory Filter Critical
open Stress (ConformalLaw)
open Stress.Multiple.Expansion.Window (kelvin)
open Stress.Fixed.Construction.WallGate.Thin.Law
  (trim continuous_trim trim_le trim_le_abs trim_eventually)
open scoped Topology
open Row (pair pair_symm)

variable {μ : FieldLaw 2} {Δ : ℝ} {X Y : Row}

theorem Positive.nonneg (hp : Positive μ Δ) (hc : ConformalLaw μ Δ)
    (hx : X.inside) (hs : X.square μ) : 0 ≤ pair μ X (X.invert Δ) := by
  let f := X.apply
  let g := (X.invert Δ).apply
  have hi := hs.product (hs.invert hc hx.good)
  have ht : Tendsto (fun n => ∫ ω, trim n (f ω) * trim n (g ω) ∂μ.toMeasure)
      atTop (𝓝 (pair μ X (X.invert Δ))) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => |f ω * g ω|)
      (fun n => (((continuous_trim n).comp X.continuous_apply).mul
        ((continuous_trim n).comp (X.invert Δ).continuous_apply)).aestronglyMeasurable)
      hi.abs ?_ ?_
    · intro n
      filter_upwards with ω
      rw [Real.norm_eq_abs,abs_mul,abs_mul]
      exact mul_le_mul (trim_le_abs ..) (trim_le_abs ..) (abs_nonneg _) (abs_nonneg _)
    filter_upwards with ω
    apply tendsto_const_nhds.congr'
    filter_upwards [trim_eventually (f ω),trim_eventually (g ω)] with n hu hv
    rw [hu,hv]
  refine ge_of_tendsto' ht fun n => ?_
  exact hp X.color X.test (trim n ∘ X.rule) hx ((continuous_trim n).comp X.continuous)
    ⟨n,fun _ => trim_le _ _⟩

theorem Row.reflected_symm (hc : ConformalLaw μ Δ) (hx : X.good) (hy : Y.good) :
    pair μ Y (X.invert Δ) = pair μ X (Y.invert Δ) := by
  rw [Row.pair_invert hc hy (hx.invert Δ),Row.invert_invert hx,pair_symm]

theorem Positive.cauchy (hp : Positive μ Δ) (hc : ConformalLaw μ Δ)
    (hx : X.inside) (hy : Y.inside) (hs : X.square μ) (ht : Y.square μ) :
    pair μ X (Y.invert Δ) ^ 2 ≤ pair μ X (X.invert Δ) * pair μ Y (Y.invert Δ) := by
  have h₁ := hs.invert hc hx.good
  have h₂ := ht.invert hc hy.good
  refine Row.quadratic fun t => ?_
  have hh := hp.nonneg hc (hx.join hy t 1) (hs.join ht t 1)
  change 0 ≤ pair μ (X.join Y t 1) ((X.invert Δ).join (Y.invert Δ) t 1) at hh
  rw [Row.pair_join_left hs ht (h₁.join h₂ t 1),Row.pair_join_right h₁ h₂ hs,
    Row.pair_join_right h₁ h₂ ht,Row.reflected_symm hc hx.good hy.good,one_mul,one_mul,
    one_mul] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere
