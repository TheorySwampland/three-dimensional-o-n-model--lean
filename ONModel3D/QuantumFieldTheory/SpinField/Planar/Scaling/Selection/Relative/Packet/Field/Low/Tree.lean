module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Tree.Word
import Mathlib.Tactic.Linarith

/-! The dilation in the field pairing is the product of the
successive widths. Expand the exterior table only after replacing
all posterior steps by a single terminal channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low

open Critical MeasureTheory Reference Meet Meet.Reading Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (extent)
open Equator.Rigid (normalizedLaw)
open Finset
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [Nonempty A] {n : ℕ}

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}

omit [Nonempty A] in
private theorem linear {q : Letters A} {μ : FieldLaw 2} (W : Reader A)
    (T : Finset Site) (g : (↥T → A) → ℝ) {F : Field 2 → ℝ} (hiF : Integrable F μ.toMeasure)
    (Y : Hilbert q) (hY : ∀ x, ⟪(Hilbert.tests q).word T x,Y⟫ =
      ∫ ω, F ω * probability W T x ω ∂μ.toMeasure) :
    ⟪(Hilbert.tests q).expand T g,Y⟫ = ∫ ω, F ω * value W T g ω ∂μ.toMeasure := by
  have hint (x : ↥T → A) :
      Integrable (fun ω => g x * (F ω * probability W T x ω)) μ.toMeasure := by
    simp_rw [mul_comm (F _) (probability _ _ _ _)]
    exact (Image.weighted_integrable (Image.weight_measurable W _ x)
      (Image.weight_bounds W _ x) hiF).const_mul _
  rw [Tests.expand,sum_inner]
  simp only [value,mul_sum,mul_left_comm (F _) (g _)]
  rw [integral_finsetSum _ (fun x _ => hint x)]
  refine sum_congr rfl fun x _ => ?_
  rw [real_inner_smul_left,integral_const_mul]
  rw [hY]

private theorem single {r : ℕ} {J : Channel (width r) A}
    {q : Letters A} {μ : FieldLaw 2} {W : Reader A} {a : ℝ}
    (hj : J.push q = q) (hc : Mixing.Interior J) (hh : Homogeneous q)
    (hμ : ConformalLaw μ Δ) (hw : Realizes μ Δ J q W a) (hn : n ≤ r)
    {T : Finset Site} (hT : 0 ∉ T) (g : (↥T → A) → ℝ) (f : (↥(box n) → A) → ℝ) :
    ⟪(Hilbert.tests q).expand T g,Orbit.step hj ((Hilbert.tests q).expand (box n) f)⟫ =
      ∫ ω, mean W n f (Sensor.D Δ r ω) * value W T g ω ∂μ.toMeasure := by
  let F (ω : Field 2) := mean W n f (Sensor.D Δ r ω)
  have hiF : Integrable F μ.toMeasure := by
    refine (integrable_const (∑ x, |f x|)).mono' ((mean_measurable W n f).comp
      (Sensor.preserving hμ r).measurable).aestronglyMeasurable ?_
    exact .of_forall fun ω => (Real.norm_eq_abs _).trans_le (abs_mean_le W n f _)
  exact linear W T g hiF _ fun x => remote_word hj hc hh hμ hw hn hT x f

theorem tree (v : Model Q Δ m A) {T : Finset Site} (hT : (0 : Site) ∉ T)
    (g : (↥T → A) → ℝ) (f : (↥(box n) → A) → ℝ) (k : ℕ)
    (hk : 4*((n:ℝ)+1) < (width m:ℝ)^(k+1)) :
    ⟪(Hilbert.tests v.q).expand T g,
      (Orbit.step v.fixed ^ (k+1)) ((Hilbert.tests v.q).expand (box n) f)⟫ =
      ∫ ω, mean v.W n f (Sensor.D Δ (extent m k) ω) *
        value v.W T g ω ∂(normalizedLaw Q).toMeasure := by
  have hn : n ≤ extent m k := by
    rw [← Nat.cast_pow,← Recovery.Layer.Band.Tree.width_extent,width] at hk
    push_cast at hk
    exact_mod_cast (show (n:ℝ) ≤ extent m k by linarith only [hk,Nat.cast_nonneg (α := ℝ) n])
  obtain ⟨J,hi,_,hm,he⟩ := compressed v.interior v.actual.margin k
  have hj := stationary_tree v.fixed v.interior hi he
  have hμ := v.system.normalized
  have hw := realization v.interior hμ v.actual hi hm he
  rw [posterior_tree v.fixed v.interior hi he hj]
  exact single hj hi v.homogeneous hμ hw hn hT g f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low
end
