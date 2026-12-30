module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Low
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.First
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Mean over a finite symmetry group of the spins, and centering in the
law. Neither increases the prediction at a wall by more than a fixed
factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory
open Critical Stress.Fixed Stress.Fixed.Construction
open scoped Classical

local notation "Ω" => SpinConfiguration 2

/-- A finite group acting on the spins which keeps the law, all free
cubes and all centered cubes. -/
structure Acts {Γ : Type} [Group Γ] (T : Γ → Ω → Ω) (ν : ProbabilityMeasure Ω) : Prop where
  mul : ∀ a b σ, T a (T b σ) = T (a*b) σ
  one : ∀ σ, T 1 σ = σ
  continuous : ∀ a, Continuous (T a)
  law : ∀ a, MeasurePreserving (T a) ν.toMeasure ν.toMeasure
  free : ∀ a n, MeasurePreserving (T a) (freeCube n).toMeasure (freeCube n).toMeasure
  average : ∀ a n {X : Ω → ℝ}, Measurable X → ∀ σ,
    gibbsAverage (box n) (fun τ => X (T a τ)) σ = gibbsAverage (box n) X (T a σ)
  cube : ∀ a n {X : Ω → ℝ}, DependsOn X (box n : Set Site) →
    DependsOn (fun σ => X (T a σ)) (box n : Set Site)

variable {Γ : Type} [Group Γ] [Fintype Γ] {T : Γ → Ω → Ω} {ν : ProbabilityMeasure Ω} {X Y : Ω → ℝ}

/-- The mean over the group. -/
def mean (T : Γ → Ω → Ω) (X : Ω → ℝ) (σ : Ω) : ℝ := (Fintype.card Γ:ℝ)⁻¹*∑ a, X (T a σ)

def center (ν : ProbabilityMeasure Ω) (X : Ω → ℝ) (σ : Ω) : ℝ := X σ-∫ τ, X τ ∂ν.toMeasure

/-- Symmetric functions with mean zero. -/
def Balanced (T : Γ → Ω → Ω) (ν : ProbabilityMeasure Ω) : Set (Ω → ℝ) :=
  {X | (∀ a σ, X (T a σ) = X σ) ∧ ∫ σ, X σ ∂ν.toMeasure = 0}

omit [Fintype Γ] in
theorem act_bounded (h : Acts T ν) (hX : IsBoundedObservable X) (a : Γ) :
    IsBoundedObservable fun σ => X (T a σ) :=
  ⟨hX.1.comp (h.continuous a).measurable,hX.2.choose,fun _ => hX.2.choose_spec _⟩

theorem mean_bounded (h : Acts T ν) (hX : IsBoundedObservable X) : IsBoundedObservable (mean T X) :=
  (bounded_sum univ fun a _ => act_bounded h hX a).smul _

theorem mean_bound {B : ℝ} (hB : ∀ σ, |X σ| ≤ B) (σ : Ω) : |mean T X σ| ≤ B := by
  have hc : (0:ℝ) < Fintype.card Γ := Nat.cast_pos.mpr Fintype.card_pos
  rw [mean,abs_mul,abs_of_pos (inv_pos.mpr hc),inv_mul_le_iff₀ hc]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ B fun a _ => hB _).trans_eq ?_)
  rw [nsmul_eq_mul,card_univ]

theorem mean_symmetric (h : Acts T ν) (b : Γ) (σ : Ω) : mean T X (T b σ) = mean T X σ := by
  refine congrArg ((Fintype.card Γ:ℝ)⁻¹*·) ?_
  simp only [h.mul]
  exact Fintype.sum_equiv (Equiv.mulRight b) _ _ fun a => rfl

theorem mean_fixed (hX : ∀ a σ, X (T a σ) = X σ) : mean T X = X := by
  funext σ
  have hc : (Fintype.card Γ:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [mean,hX,sum_const,card_univ,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ hc _

omit [Group Γ] in
theorem mean_sub (T : Γ → Ω → Ω) (X Y : Ω → ℝ) :
    mean T (fun σ => X σ-Y σ) = fun σ => mean T X σ-mean T Y σ := by
  funext σ
  simp only [mean,sum_sub_distrib,mul_sub]

theorem mean_integral (h : Acts T ν) (hX : IsBoundedObservable X) :
    ∫ σ, mean T X σ ∂ν.toMeasure = ∫ σ, X σ ∂ν.toMeasure := by
  have hi (a : Γ) : ∫ σ, X (T a σ) ∂ν.toMeasure = ∫ σ, X σ ∂ν.toMeasure := by
    conv_rhs => rw [← (h.law a).map_eq]
    exact (integral_map (h.law a).measurable.aemeasurable (by
      rw [(h.law a).map_eq]; exact hX.1.aestronglyMeasurable)).symm
  have hc : (Fintype.card Γ:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold mean
  rw [integral_const_mul,integral_finsetSum _ fun a _ => (act_bounded h hX a).integrable _]
  simp only [hi,sum_const,card_univ,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ hc _

theorem mean_support (h : Acts T ν) {n : ℕ} (hX : DependsOn X (box n : Set Site)) :
    DependsOn (mean T X) (box n : Set Site) := fun _ _ e =>
  congrArg ((Fintype.card Γ:ℝ)⁻¹*·) (sum_congr rfl fun a _ => h.cube a n hX e)

theorem mean_prediction (h : Acts T ν) (hX : IsBoundedObservable X) (n : ℕ) :
    prediction (mean T X) n ≤ prediction X n := by
  have hone (a : Γ) : prediction (fun σ => X (T a σ)) n = prediction X n := by
    rw [prediction_eq_gibbsAverage (act_bounded h hX a).1,prediction_eq_gibbsAverage hX.1]
    simp only [h.average a (n-1) hX.1]
    have hG := (hX.gibbsAverage (box (n-1))).1.abs
    conv_rhs => rw [← (h.free a n).map_eq]
    exact (integral_map (h.free a n).measurable.aemeasurable (by
      rw [(h.free a n).map_eq]; exact hG.aestronglyMeasurable)).symm
  have hc : (0:ℝ) < Fintype.card Γ := Nat.cast_pos.mpr Fintype.card_pos
  have he : mean T X = (Fintype.card Γ:ℝ)⁻¹ • ∑ a, fun σ => X (T a σ) := by
    funext σ
    rw [Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
    rfl
  rw [he,prediction_smul,abs_of_pos (inv_pos.mpr hc),inv_mul_le_iff₀ hc]
  refine (Gap.Screen.Flow.prediction_sum (fun a _ => act_bounded h hX a) n).trans_eq ?_
  simp only [hone,sum_const,card_univ,nsmul_eq_mul]

theorem center_bounded (hX : IsBoundedObservable X) : IsBoundedObservable (center ν X) :=
  hX.sub (.of_continuous continuous_const)

theorem center_bound {B : ℝ} (hB : ∀ σ, |X σ| ≤ B) (σ : Ω) :
    |center ν X σ| ≤ 2*B := by
  have h : |∫ τ, X τ ∂ν.toMeasure| ≤ B := by
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono_of_nonneg (.of_forall fun τ => abs_nonneg _) (integrable_const B)
      (.of_forall hB)).trans_eq ?_
    rw [integral_const,probReal_univ,one_smul]
  exact (abs_sub _ _).trans ((add_le_add (hB σ) h).trans_eq (two_mul B).symm)

theorem center_balanced (h : Acts T ν) (hX : IsBoundedObservable X) :
    center ν (mean T X) ∈ Balanced T ν := by
  refine ⟨fun a σ => congrArg (· - _) (mean_symmetric h a σ),?_⟩
  unfold center
  rw [integral_sub ((mean_bounded h hX).integrable _) (integrable_const _),integral_const,
    probReal_univ,one_smul,sub_self]

theorem center_fixed (hX : X ∈ Balanced T ν) : center ν (mean T X) = X := by
  funext σ
  rw [mean_fixed hX.1,center,hX.2,sub_zero]

theorem center_sub (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) :
    center ν (fun σ => X σ-Y σ) = fun σ => center ν X σ-center ν Y σ := by
  funext σ
  simp only [center]
  rw [integral_sub (hX.integrable _) (hY.integrable _)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
