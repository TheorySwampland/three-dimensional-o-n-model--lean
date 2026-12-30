module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Diagonal.Envelope
import Mathlib.Tactic.Ring

/-! Move the point probe to the smooth side of the pairing. Subtract
the second endpoint before making the change of order. The same
translation acts on the value at the moving site and on its neighbor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Diagonal

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open Motion
open scoped Topology

open Equator.Quiet.Profile.Insertion (kernel kernel_smooth kernel_compact)
open Insertion (kernel_measurable kernel_nonneg regularPart plateau plateau_smooth)

variable {K : Kernel} {m : Point 2 → ℝ} {f : Point 2 → ℝ} {h : ℝ}

theorem regular_measurable (hk : Measurable (Function.uncurry K)) (ε h : ℝ) :
    Measurable (fun v : (Point 2 × Point 2) × Point 2 =>
      regularPart ε (probe h v.1.1) v.1.2 (K v.1.2) v.2) := by
  let Y := (Point 2 × Point 2) × Point 2
  have h₁ : Measurable (fun v : Y => v.1.1) := measurable_fst.comp measurable_fst
  have h₂ : Measurable (fun v : Y => v.1.2) := measurable_snd.comp measurable_fst
  have hp := (kernel_measurable h).comp (measurable_snd.sub h₁)
  have hz := (kernel_measurable h).comp (h₂.sub h₁)
  exact (hp.sub (hz.mul ((plateau_smooth ε).continuous.measurable.comp measurable_snd))).mul
    (hk.comp (h₂.prodMk measurable_snd))

theorem tested_measurable (hk : Measurable (Function.uncurry K)) (hm : Measurable m) (ε h : ℝ) :
    Measurable (Function.uncurry (tested K m ε h)) := by
  have hp : Measurable (fun x : Point 2 × Point 2 => probe h x.1 x.2) :=
    (kernel_measurable h).comp (measurable_snd.sub measurable_fst)
  exact (hp.mul (hm.comp measurable_snd)).add
    ((regular_measurable hk ε h).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem probe_integrable (hf : Integrable f) (hh : 0 < h) (z : Point 2) :
    Integrable (fun q => f q * probe h q z) := by
  obtain ⟨B, hb⟩ := (kernel_smooth h).continuous.bounded_above_of_compact_support (kernel_compact hh)
  exact hf.mul_bdd ((kernel_measurable h).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (.of_forall fun p => hb (z-p))

theorem sensor_integrable (hf : Integrable f) (hh : 0 < h) (z : Point 2) :
    Integrable (fun t => f (z - h • t)) sensor := by
  obtain ⟨B, hb⟩ := (kernel_smooth 1).continuous.bounded_above_of_compact_support (kernel_compact one_pos)
  rw [sensor, integrable_withDensity_iff_integrable_smul' (kernel_measurable 1).ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (kernel_nonneg one_pos _), smul_eq_mul]
  exact ((hf.comp_sub_left z).comp_smul hh.ne').bdd_mul
    (kernel_measurable 1).aestronglyMeasurable (.of_forall hb)

theorem convolve_part (hf : Integrable f) (hh : 0 < h) (ε : ℝ) (z q : Point 2)
    (k : Point 2 → ℝ) :
    (∫ p, f p * regularPart ε (probe h p) z k q) =
      ∫ t, regularPart ε (fun y => f (y - h • t)) z k q ∂sensor := by
  have he (p : Point 2) : f p * regularPart ε (probe h p) z k q =
      (f p * probe h p q - (f p * probe h p z) * plateau ε q) * k q := by
    rw [regularPart, ← mul_assoc, mul_sub, ← mul_assoc]
  simp only [he]
  simp only [regularPart, integral_mul_const,
    integral_sub (probe_integrable hf hh q) ((probe_integrable hf hh z).mul_const (plateau ε q)),
    integral_sub (sensor_integrable hf hh q) ((sensor_integrable hf hh z).mul_const (plateau ε q)),
    integral_probe hh]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Diagonal
end
