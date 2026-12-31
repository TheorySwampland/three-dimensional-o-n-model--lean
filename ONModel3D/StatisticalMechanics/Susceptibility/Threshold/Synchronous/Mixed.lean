module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous.Square
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous.Wick
import Mathlib.MeasureTheory.Integral.Prod

/-! The first replica may use a finite free box and the second one the
full free law. The mixed character is bounded by the square of the
full-lattice moment, including the case of a vanishing moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous

open MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm
open QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral

abbrev Law := ProbabilityMeasure (SpinConfiguration 2)

def mixed (μ ν : Law) : Double →ₗ[ℝ] ℝ where
  toFun K := ∫ z, K (XY.points Site z.1, XY.points Site z.2)
    ∂μ.toMeasure.prod ν.toMeasure
  map_add' K L := integral_add
    ((K.continuous.comp ((XY.points Site).continuous.prodMap
      (XY.points Site).continuous)).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((L.continuous.comp ((XY.points Site).continuous.prodMap
      (XY.points Site).continuous)).integrable_of_hasCompactSupport (.of_compactSpace _))
  map_smul' c _ := integral_const_mul c _

theorem mixed_apply (μ ν : Law) (K : Double) :
    mixed μ ν K = ∫ z, K (XY.points Site z.1, XY.points Site z.2)
      ∂μ.toMeasure.prod ν.toMeasure := rfl

namespace Wick

variable {μ : Law} {β : ℝ} {Λ : Finset Site} {p q : XY.Charge Site}
  {I J : Type} [Fintype J]

def Inside (Λ : Finset Site) (p : XY.Charge Site) : Prop :=
  ∃ P : XY.Charge ↥Λ, relabel Subtype.val P = p

theorem inside_one (Λ : Finset Site) : Inside Λ 1 := ⟨1,map_one _⟩

theorem inside_site {x : Site} (hx : x ∈ Λ) : Inside Λ (XY.evaluation x) :=
  ⟨XY.evaluation (⟨x,hx⟩ : ↥Λ),relabel_evaluation _ _⟩

theorem Inside.mul (hp : Inside Λ p) (hq : Inside Λ q) : Inside Λ (p*q) := by
  obtain ⟨P,rfl⟩ := hp
  obtain ⟨Q,rfl⟩ := hq
  exact ⟨P*Q,map_mul _ _ _⟩

theorem Inside.div (hp : Inside Λ p) (hq : Inside Λ q) : Inside Λ (p/q) := by
  obtain ⟨P,rfl⟩ := hp
  obtain ⟨Q,rfl⟩ := hq
  exact ⟨P/Q,map_div _ _ _⟩

theorem Inside.comparison (hp : Inside Λ p) (hβ : 0 ≤ β)
    (hμ : μ = XY.freeLaw β Λ ∨ μ = XY.freeState β) :
    0 ≤ readCharge μ p ∧ readCharge μ p ≤ readCharge (XY.freeState β) p := by
  rcases hμ with rfl|rfl
  · obtain ⟨P,rfl⟩ := hp
    have h := XY.readings_le_free_cluster hβ le_rfl (Finset.Subset.refl Λ)
      eventually_subset_box (XY.freeState_cluster β) P 1
    rw [XY.readings_charge_one,XY.readings_charge_one] at h
    rw [readCharge_moment,readCharge_moment]
    refine ⟨?_,h⟩
    rw [← freeGraph_fourier hβ]
    exact XY.fourier_nonneg _ (freeGraph hβ Λ).nonneg _
  exact ⟨(QuantumFieldTheory.SpinField.NonGaussian.Dipole.local_charge p).nonneg hβ,le_rfl⟩

def angle (b : Bool) : C((Site → Circle) × (Site → Circle),Site → Circle) :=
  if b then ⟨fun z => z.2 * z.1,continuous_snd.mul continuous_fst⟩
  else ⟨fun z => z.2 / z.1,continuous_snd.div' continuous_fst⟩

def joint (b : Bool) (p : XY.Charge Site) : Double :=
  (Separation.character p).comp (angle b)

theorem joint_one (b : Bool) : joint b 1 = 1 := by
  ext z
  change XY.re (1:Circle) = 1
  simp [XY.re]

theorem joint_mul (b : Bool) (p q : XY.Charge Site) :
    joint b p * joint b q = (1/2:ℝ) • (joint b (p*q) + joint b (p/q)) := by
  ext z
  let t := angle b z
  change XY.re (p t) * XY.re (q t) =
    (1/2 : ℝ) * (XY.re (p t * q t) + XY.re (p t / q t))
  rw [XY.real_mul,XY.real_div]
  ring

def window (b : Bool) (q : J → XY.Charge Site) (a : J → ℝ) : Double :=
  ∑ j, a j • joint b (q j)

theorem window_true (q : J → XY.Charge Site) (a : J → ℝ) :
    window true q a = Replica.plus q a := by
  ext z
  rw [window,ContinuousMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change a j * XY.re (q j (z.2 * z.1)) = a j * XY.re (q j z.1 * q j z.2)
  rw [map_mul,mul_comm (q j z.2)]

theorem window_false (q : J → XY.Charge Site) (a : J → ℝ) :
    window false q a = Replica.minus q a := by
  ext z
  rw [window,ContinuousMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change a j * XY.re (q j (z.2 / z.1)) = a j * XY.re (q j z.2 / q j z.1)
  rw [map_div]

theorem Inside.phase (hp : Inside Λ p) (hβ : 0 ≤ β) (z : Circle) :
    (∫ τ, XY.re (p (XY.points Site τ) * z) ∂(XY.freeState β).toMeasure) =
      readCharge (XY.freeState β) p * XY.re z := by
  obtain ⟨P,rfl⟩ := hp
  rw [readCharge_moment]
  change readings (XY.freeState β) (observe (XY.chargeTest P z)) = _
  rw [XY.readings_charge,Complex.mul_re,XY.free_moment_real hβ,zero_mul,sub_zero]
  rfl

theorem Inside.integral (hp : Inside Λ p) (hβ : 0 ≤ β) (b : Bool) (σ : SpinConfiguration 2) :
    (∫ τ, joint b p (XY.points Site σ,XY.points Site τ) ∂(XY.freeState β).toMeasure) =
      readCharge (XY.freeState β) p * cosine p σ := by
  rw [cosine_apply]
  cases b
  · change (∫ τ, XY.re (p (XY.points Site τ / XY.points Site σ)) ∂(XY.freeState β).toMeasure) = _
    simp_rw [map_div,div_eq_mul_inv]
    rw [hp.phase hβ,XY.re,Circle.coe_inv_eq_conj,Complex.conj_re]
    rfl
  · change (∫ τ, XY.re (p (XY.points Site τ * XY.points Site σ)) ∂(XY.freeState β).toMeasure) = _
    simp_rw [map_mul]
    exact hp.phase hβ _

theorem Inside.mixed_le (hp : Inside Λ p) (hβ : 0 ≤ β)
    (hμ : μ = XY.freeLaw β Λ ∨ μ = XY.freeState β) (b : Bool) :
    |mixed μ (XY.freeState β) (joint b p)| ≤ readCharge (XY.freeState β) p ^ 2 := by
  have hi : Integrable (fun z => joint b p (XY.points Site z.1,XY.points Site z.2))
      (μ.toMeasure.prod (XY.freeState β).toMeasure) := ((joint b p).continuous.comp ((XY.points Site).continuous.prodMap
    (XY.points Site).continuous)).integrable_of_hasCompactSupport
      (μ := μ.toMeasure.prod (XY.freeState β).toMeasure) (.of_compactSpace _)
  rw [mixed_apply,integral_prod _ hi]
  simp_rw [hp.integral hβ b]
  rw [integral_const_mul]
  have h := hp.comparison hβ hμ
  have hn := h.1.trans h.2
  change |readCharge (XY.freeState β) p * readCharge μ p| ≤ _
  rw [abs_of_nonneg (mul_nonneg hn h.1),sq]
  exact mul_le_mul_of_nonneg_left h.2 hn

end Wick

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous
end
