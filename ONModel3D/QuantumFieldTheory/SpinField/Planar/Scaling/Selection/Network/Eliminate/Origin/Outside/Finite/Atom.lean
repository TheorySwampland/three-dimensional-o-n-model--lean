module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Finite.Screened
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! Finite atomic masses and total variation for exterior tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open Finset MeasureTheory

variable {Ω W X Z : Type} [MeasurableSpace Ω] {ρ : Measure Ω} {A : Ω → ℝ}

/-- The weighted mass in one fibre, with no normalization. -/
def deposit (ρ : Measure Ω) (A : Ω → ℝ) (w : Ω → W) (u : W) : ℝ :=
  ∫ ω in {y | w y = u}, A ω ∂ρ

theorem deposit_nonneg (hA : ∀ ω, 0 ≤ A ω) (w : Ω → W) (u : W) :
    0 ≤ deposit ρ A w u := integral_nonneg hA

theorem deposit_one (ρ : Measure Ω) (w : Ω → W) (u : W) :
    deposit ρ (fun _ => 1) w u = ρ.real {ω | w ω = u} := by
  simp only [deposit,setIntegral_const,smul_eq_mul,mul_one]

variable [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W] {w : Ω → W}

theorem deposit_average (hA : Integrable A ρ) (hw : Measurable w) (f : W → ℝ) :
    (∑ u, deposit ρ A w u * f u) = ∫ ω, A ω * f (w ω) ∂ρ := by
  classical
  let G (u : W) := {ω | w ω = u}
  have hG (u) : MeasurableSet (G u) := hw (measurableSet_singleton u)
  have hi (u) (_ : u ∈ univ) : Integrable (fun ω => (G u).indicator A ω * f u) ρ :=
    (hA.indicator (hG u)).mul_const _
  calc
    _ = ∫ ω, ∑ u, (G u).indicator A ω * f u ∂ρ := by
      rw [integral_finsetSum _ hi]
      refine sum_congr rfl fun u _ => ?_
      rw [integral_mul_const,integral_indicator (hG u)]
      rfl
    _ = _ := by
      refine integral_congr_ae (.of_forall fun ω => ?_)
      simp [G,Set.indicator,ite_mul]

variable [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] {x : Ω → X}

/-- Unit tests control every atom simultaneously, including null rows. -/
theorem deposit_tv (hA : Integrable A ρ) (hw : Measurable w) (hx : Measurable x)
    (b : W → X → ℝ) {δ : ℝ}
    (he : ∀ f : W → X → ℝ, (∀ u v, |f u v| ≤ 1) →
      |(∫ ω, A ω * f (w ω) (x ω) ∂ρ) -
        ∫ ω, A ω * (∑ i, b (w ω) i * f (w ω) i) ∂ρ| ≤ δ) :
    ∑ t : W × X, |deposit ρ A (fun ω => (w ω,x ω)) t - deposit ρ A w t.1 * b t.1 t.2| ≤ δ := by
  let d (t : W × X) := deposit ρ A (fun ω => (w ω,x ω)) t - deposit ρ A w t.1 * b t.1 t.2
  let f (t : W × X) : ℝ := if 0 ≤ d t then 1 else -1
  have hf (t) : |f t| ≤ 1 := by unfold f; split <;> simp
  have h (t) : |d t| = d t * f t := by
    unfold f
    split
    · next h => rw [abs_of_nonneg h,mul_one]
    · next h => rw [abs_of_neg (not_le.mp h),mul_neg,mul_one]
  have hit := he (fun u v => f (u,v)) (fun _ _ => hf _)
  have h₁ := deposit_average hA (hw.prodMk hx) f
  have h₂ := deposit_average hA hw (fun u => ∑ i, b u i * f (u,i))
  change |(∫ ω, A ω * f (w ω,x ω) ∂ρ) -
      ∫ ω, A ω * (∑ i, b (w ω) i * f (w ω,i)) ∂ρ| ≤ δ at hit
  rw [← h₁, ← h₂] at hit
  change (∑ t, |d t|) ≤ δ
  simp only [h]
  simp only [d,sub_mul,sum_sub_distrib]
  refine le_trans ?_ ((le_abs_self _).trans hit)
  exact le_of_eq (by simp only [Fintype.sum_prod_type,mul_assoc,mul_sum])

omit [MeasurableSpace W] [MeasurableSingletonClass W] [Fintype W]
    [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem Screened.project {C δ : ℝ} {z : W → Z} (h : Screened ρ A w x z C δ)
    {Y : Type} (e : W → Y) {z' : Y → Z} (he : ∀ u, z' (e u) = z u) :
    Screened ρ A (e ∘ w) x z' C δ := by
  obtain ⟨b,hb,ht,hi,hj,hk⟩ := h
  refine ⟨b,hb,ht,?_,?_,?_⟩
  · intro f hf
    simp only [Function.comp_apply,he]
    exact hi (fun u v => f (e u) v) (fun _ _ => hf _ _)
  · intro f hf
    simp only [Function.comp_apply,he]
    exact hj (fun u v => f (e u) v) (fun _ _ => hf _ _)
  · intro f hf
    simp only [Function.comp_apply,he]
    exact hk _ hf

variable [IsFiniteMeasure ρ]

theorem Screened.atomic {C δ : ℝ} {z : W → Z} (h : Screened ρ A w x z C δ)
    (hA : Integrable A ρ) (hw : Measurable w) (hx : Measurable x) :
    let p := deposit ρ (fun _ => 1) w
    let q := deposit ρ A w
    let d (ω) := (w ω, x ω)
    ∃ b : Z → X → ℝ, (∀ j i, 0 ≤ b j i) ∧ (∀ j, ∑ i, b j i = 1) ∧
      (∑ t : W × X, |deposit ρ (fun _ => 1) d t - p t.1 * b (z t.1) t.2|) ≤ δ ∧
      (∑ t : W × X, |deposit ρ A d t - q t.1 * b (z t.1) t.2|) ≤ (5 + 2*C)*δ ∧
      ∀ f : Z → ℝ, (∀ j, 0 ≤ f j ∧ f j ≤ 1) →
        ∑ u, q u * f (z u) ≤ C * (∑ u, p u * f (z u)) + 2*δ := by
  obtain ⟨b,hb,ht,hi,hj,hk⟩ := h
  have h₁ : Integrable (fun _ => (1:ℝ)) ρ := integrable_const _
  refine ⟨b,hb,ht,deposit_tv h₁ hw hx (fun u => b (z u)) ?_,
    deposit_tv hA hw hx (fun u => b (z u)) hj,?_⟩
  · intro f hf
    simpa only [one_mul] using hi f hf
  · intro f hf
    rw [deposit_average hA hw (fun u => f (z u)),deposit_average h₁ hw (fun u => f (z u))]
    simpa only [one_mul] using hk f hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end
