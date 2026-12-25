module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Plane
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Rotations of two components act on the matrix of the weighted second powers of the
spins as derivations with zero mean, cascade/tilt.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

open MeasureTheory Filter
open QuantumFieldTheory.SpinField.Critical

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {a b k l : Fin N}
  {G G' D D' : SpinConfiguration N → ℝ} {S : Finset Site} {v : Site → ℝ}

/-- The matrix of the weighted second powers. -/
def gram (S : Finset Site) (v : Site → ℝ) (k l : Fin N) (σ : SpinConfiguration N) : ℝ :=
  ∑ x ∈ S, v x * ((σ x).val k * (σ x).val l)

theorem continuous_component (x : Site) (k : Fin N) :
    Continuous fun σ : SpinConfiguration N => (σ x).val k :=
  (EuclideanSpace.proj k).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))

@[fun_prop] theorem continuous_gram (S : Finset Site) (v : Site → ℝ) (k l : Fin N) :
    Continuous (gram S v k l) :=
  continuous_finsetSum _ fun x _ =>
    continuous_const.mul ((continuous_component x k).mul (continuous_component x l))

theorem gram_comm (S : Finset Site) (v : Site → ℝ) (k l : Fin N) : gram S v k l = gram S v l k :=
  funext fun σ => Finset.sum_congr rfl fun x _ => by ring

theorem planeRotation_rest (h : a ≠ b) (s : ℝ) (w : SpinSpace N) (ha : k ≠ a) (hb : k ≠ b) :
    planeRotation h s w k = w k := by
  change planeTurn a b s w k = _
  simp [planeTurn, ha, hb]

theorem planeRotation_zero (h : a ≠ b) (w : SpinSpace N) : planeRotation h 0 w = w := by
  ext k
  by_cases ha : k = a
  · subst ha; simp [planeRotation_first]
  by_cases hb : k = b
  · subst hb; simp [planeRotation_second]
  exact planeRotation_rest h 0 w ha hb

theorem planeRotation_add (h : a ≠ b) (s r : ℝ) (w : SpinSpace N) :
    planeRotation h (s + r) w = planeRotation h r (planeRotation h s w) := by
  ext k
  by_cases ha : k = a
  · subst ha
    simp only [planeRotation_first, planeRotation_second, Real.cos_add, Real.sin_add]
    ring
  by_cases hb : k = b
  · subst hb
    simp only [planeRotation_first, planeRotation_second, Real.cos_add, Real.sin_add]
    ring
  simp only [planeRotation_rest h _ _ ha hb]

theorem rotate_zero (h : a ≠ b) (σ : SpinConfiguration N) : rotate (planeRotation h 0) σ = σ :=
  funext fun _ => Subtype.ext (planeRotation_zero h _)

theorem rotate_add (h : a ≠ b) (s r : ℝ) (σ : SpinConfiguration N) :
    rotate (planeRotation h (s + r)) σ = rotate (planeRotation h r) (rotate (planeRotation h s) σ) :=
  funext fun _ => Subtype.ext (planeRotation_add h s r _)

/-- The derivative of an observable along the rotations of the plane `(a, b)`. -/
def Turns (h : a ≠ b) (G D : SpinConfiguration N → ℝ) : Prop :=
  ∀ σ, HasDerivAt (fun r => G (rotate (planeRotation h r) σ)) (D σ) 0

namespace Turns

variable {h : a ≠ b}

theorem congr (hG : Turns h G D) (e : ∀ σ, D σ = D' σ) : Turns h G D' := fun σ =>
  (hG σ).congr_deriv (e σ)

theorem const (h : a ≠ b) (c : ℝ) : Turns (N := N) h (fun _ => c) fun _ => 0 := fun _ =>
  hasDerivAt_const _ _

theorem add (hG : Turns h G D) (hG' : Turns h G' D') :
    Turns h (fun σ => G σ + G' σ) fun σ => D σ + D' σ := fun σ => (hG σ).add (hG' σ)

theorem sub (hG : Turns h G D) (hG' : Turns h G' D') :
    Turns h (fun σ => G σ - G' σ) fun σ => D σ - D' σ := fun σ => (hG σ).sub (hG' σ)

theorem mul (hG : Turns h G D) (hG' : Turns h G' D') :
    Turns h (fun σ => G σ * G' σ) fun σ => D σ * G' σ + G σ * D' σ := fun σ => by
  have := (hG σ).mul (hG' σ)
  rwa [rotate_zero] at this

theorem exp (hG : Turns h G D) :
    Turns h (fun σ => Real.exp (G σ)) fun σ => Real.exp (G σ) * D σ := fun σ => by
  have := (hG σ).exp
  rwa [rotate_zero] at this

/-- The mean of a derivative vanishes in an invariant state. -/
theorem mean (hs : IsSpinSymmetric ν) (hG : Turns h G D) (cG : Continuous G) (cD : Continuous D) :
    ∫ σ, D σ ∂ν.toMeasure = 0 := by
  have hc (r : ℝ) : Continuous fun σ : SpinConfiguration N => rotate (planeRotation h r) σ := by
    refine continuous_pi fun x => Continuous.subtype_mk ?_ _
    exact (planeRotation h r).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))
  have hd (s : ℝ) (σ : SpinConfiguration N) :
      HasDerivAt (fun r => G (rotate (planeRotation h r) σ)) (D (rotate (planeRotation h s) σ)) s := by
    have h1 := hG (rotate (planeRotation h s) σ)
    have h2 : HasDerivAt (fun r : ℝ => r - s) 1 s := (hasDerivAt_id s).sub_const s
    have h3 := HasDerivAt.comp s (h₂ := fun r => G (rotate (planeRotation h r)
      (rotate (planeRotation h s) σ))) (by rw [sub_self]; exact h1) h2
    rw [mul_one] at h3
    refine h3.congr_of_eventuallyEq (.of_forall fun r => ?_)
    simp only [Function.comp_apply]
    rw [← rotate_add, add_sub_cancel]
  obtain ⟨C, hC⟩ := (isCompact_range cD.abs).bddAbove
  have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν.toMeasure)
    (F := fun r σ => G (rotate (planeRotation h r) σ))
    (F' := fun r σ => D (rotate (planeRotation h r) σ)) (bound := fun _ => C) (x₀ := (0:ℝ))
    (s := Set.univ) Filter.univ_mem (.of_forall fun r => (cG.comp (hc r)).aestronglyMeasurable)
    ((cG.comp (hc 0)).integrable_of_hasCompactSupport (.of_compactSpace _))
    (cD.comp (hc 0)).aestronglyMeasurable
    (.of_forall fun σ r _ => hC ⟨_, rfl⟩) (integrable_const _)
    (.of_forall fun σ r _ => hd r σ)
  have h2 : (fun r : ℝ => ∫ σ, G (rotate (planeRotation h r) σ) ∂ν.toMeasure) =
      fun _ => ∫ σ, G σ ∂ν.toMeasure := funext fun r => hs.integral_rotate _ cG
  have h3 := h1.2
  rw [h2] at h3
  have h4 := h3.unique (hasDerivAt_const _ _)
  simpa only [rotate_zero] using h4

end Turns

/-- The derivative of the component `k`. -/
def slope (a b k : Fin N) (w : SpinSpace N) : ℝ := if k = a then w b else if k = b then -w a else 0

theorem component_turn (h : a ≠ b) (x : Site) (k : Fin N) (σ : SpinConfiguration N) :
    HasDerivAt (fun r => (rotate (planeRotation h r) σ x).val k) (slope a b k (σ x).val) 0 := by
  change HasDerivAt (fun r => planeRotation h r (σ x).val k) _ 0
  unfold slope
  by_cases ha : k = a
  · subst ha
    simp only [planeRotation_first, ite_true]
    have := ((Real.hasDerivAt_cos 0).mul_const ((σ x).val k)).add
      ((Real.hasDerivAt_sin 0).mul_const ((σ x).val b))
    exact this.congr_deriv (by simp)
  by_cases hb : k = b
  · subst hb
    simp only [planeRotation_second, ite_true, ha, ite_false]
    have := ((Real.hasDerivAt_cos 0).mul_const ((σ x).val k)).sub
      ((Real.hasDerivAt_sin 0).mul_const ((σ x).val a))
    exact this.congr_deriv (by simp)
  · simp only [planeRotation_rest h _ _ ha hb, ha, hb, ite_false]
    exact hasDerivAt_const _ _

theorem gram_turn (h : a ≠ b) (S : Finset Site) (v : Site → ℝ) (k l : Fin N) :
    Turns h (gram S v k l) fun σ => ∑ x ∈ S, v x * (slope a b k (σ x).val * (σ x).val l +
      (σ x).val k * slope a b l (σ x).val) := fun σ => by
  refine HasDerivAt.fun_sum fun x _ => ?_
  have := ((component_turn h x k σ).mul (component_turn h x l σ)).const_mul (v x)
  rwa [rotate_zero] at this

theorem turn_first (h : a ≠ b) : Turns h (gram S v a a) fun σ => 2 * gram S v a b σ :=
  (gram_turn h S v a a).congr fun σ => by
    simp only [slope, ite_true, gram, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring

theorem turn_second (h : a ≠ b) : Turns h (gram S v b b) fun σ => -(2 * gram S v a b σ) :=
  (gram_turn h S v b b).congr fun σ => by
    simp only [slope, ite_true, h.symm, ite_false, gram, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring

theorem turn_mixed (h : a ≠ b) :
    Turns h (gram S v a b) fun σ => gram S v b b σ - gram S v a a σ :=
  (gram_turn h S v a b).congr fun σ => by
    simp only [slope, ite_true, h.symm, ite_false, gram, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring

theorem turn_left (h : a ≠ b) (ha : k ≠ a) (hb : k ≠ b) :
    Turns h (gram S v a k) fun σ => gram S v b k σ :=
  (gram_turn h S v a k).congr fun σ => by
    simp only [slope, ite_true, ha, hb, ite_false, gram]
    exact Finset.sum_congr rfl fun x _ => by ring

theorem turn_right (h : a ≠ b) (ha : k ≠ a) (hb : k ≠ b) :
    Turns h (gram S v b k) fun σ => -gram S v a k σ :=
  (gram_turn h S v b k).congr fun σ => by
    simp only [slope, ite_true, ha, hb, h.symm, ite_false, gram, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring

theorem turn_other (h : a ≠ b) (ha : k ≠ a) (hb : k ≠ b) (la : l ≠ a) (lb : l ≠ b) :
    Turns h (gram S v k l) fun _ => 0 :=
  (gram_turn h S v k l).congr fun σ => by
    simp [slope, ha, hb, la, lb]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
