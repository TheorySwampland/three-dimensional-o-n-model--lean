module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Reserve

/-! Realize a varying real power of every decoded chart scale by a single bounded analytic table. The required reserve is exponential in the absolute logarithm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface

open Network Network.Flow Filter Finset MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Residue (Expands)
open Real (exp log)
open scoped Classical Topology

variable {t r : ℝ} {Δ : ℝ → ℝ}

namespace Kelvin

variable {U : Type} [MeasurableSpace U] {K : ℝ}
    {a l : U → ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (ha : Measurable a) (hl : Measurable l)
    (hp : ∀ x, |a x| * exp (r*|l x|) ≤ K)

def location : Table.Map ℝ →L[ℝ] Table.Map U :=
  N.pull l (fun x => a x * exp (r*|l x|)) hl
    (ha.mul (hl.abs.const_mul _).exp) hK
    (fun x => by rw [abs_mul,abs_of_pos (Real.exp_pos _)]; exact hp x)

theorem location_bound : ‖location hK ha hl hp‖ ≤ K :=
  N.norm_pull_le _ _ _ _ _ _

theorem location_value (g : Table.Map ℝ) (x : U) :
    location hK ha hl hp g x = a x * exp (r*|l x|) * g (l x) := rfl

def weight (Δ : ℝ → ℝ) (t : ℝ) :=
  location hK ha hl hp ∘ curve hr Δ t

theorem weight_analytic (h : AnalyticAt ℝ Δ t) :
    AnalyticAt ℝ (weight hr hK ha hl hp Δ t) t :=
  ((location hK ha hl hp).analyticAt _).comp (curve_analytic hr h)

theorem weight_value (h : AnalyticAt ℝ Δ t) :
    ∀ᶠ s in 𝓝 t, ∀ x, weight hr hK ha hl hp Δ t s x = a x * exp ((Δ s-Δ t)*l x) := by
  filter_upwards [curve_value hr h] with s hs x
  have he := congrArg (a x * exp (r*|l x|) * ·) (hs (l x))
  refine he.trans ?_
  rw [mul_assoc,← mul_assoc (exp _),← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

theorem weight_bound (h : AnalyticAt ℝ Δ t) {C H : ℝ}
    (hc : ∀ j, ‖coeff t (curve hr Δ t) j‖ ≤ C*H^j) (j : ℕ) :
    ‖coeff t (weight hr hK ha hl hp Δ t) j‖ ≤ K*C*H^j := by
  have he := (expands (weight_analytic hr hK ha hl hp h)).unique
    ((expands (curve_analytic hr h)).map (location hK ha hl hp)) (.of_forall fun _ => rfl)
  rw [he,Function.comp_apply,mul_assoc]
  exact (location hK ha hl hp).le_of_opNorm_le_of_le (location_bound _ _ _ _) (hc j)

theorem positive_scale {d₁ : U → ℝ} (hd₁ : ∀ x, 0 < d₁ x)
    (he : ∀ x, l x = log (d₁ x)) (h : AnalyticAt ℝ Δ t) :
    ∀ᶠ s in 𝓝 t, ∀ x,
      weight hr hK ha hl hp Δ t s x = a x * (d₁ x)^(Δ s-Δ t) := by
  filter_upwards [weight_value hr hK ha hl hp h] with s hs x
  exact (hs x).trans (by rw [he,Real.rpow_def_of_pos (hd₁ x),mul_comm (Δ s - Δ t)])

end Kelvin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface
end
