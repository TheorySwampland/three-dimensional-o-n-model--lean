module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Prediction
import Mathlib.Tactic

/-! Rotations with a rate at every site and integration by parts for the Gibbs
mean, continuity/predict-ward.md, section 2. The variation of the action is the
torque of the local fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict

open MeasureTheory Function LayerBridge.Capacity
open LeeYang (prior mean)
open Markov (spins vectors)
open PhaseDiagram (rotateSpin rotateSpin_measurePreserving)
open PhaseDiagram.Infrared (Generator hasDerivAt_integral_compact)
open scoped InnerProductSpace

variable {V : Type} {N : ℕ+} {J : V → V → ℝ} {h : V → SpinSpace N}
  {B : Generator N} {g : V → ℝ} {F F' G G' : (V → Spin N) → ℝ}

/-- Rotate the spin at `x` with the rate `g x`. -/
def flow (B : Generator N) (g : V → ℝ) (t : ℝ) (σ : V → Spin N) (x : V) : Spin N :=
  rotateSpin (B.rotation (t * g x)) (σ x)

theorem flow_val (B : Generator N) (g : V → ℝ) (t : ℝ) (σ : V → Spin N) (x : V) :
    (flow B g t σ x).val = B.rotation (t * g x) (σ x).val := rfl

theorem flow_zero (σ : V → Spin N) : flow B g 0 σ = σ := funext fun x => Subtype.ext (by
  rw [flow_val, zero_mul, B.rotation_zero_apply])

theorem flow_of_rate_zero {x : V} (hx : g x = 0) (t : ℝ) (σ : V → Spin N) : flow B g t σ x = σ x :=
  Subtype.ext (by rw [flow_val, hx, mul_zero, B.rotation_zero_apply])

theorem continuous_flow (B : Generator N) (g : V → ℝ) :
    Continuous fun p : ℝ × (V → Spin N) => flow B g p.1 p.2 := by
  refine continuous_pi fun x => Continuous.subtype_mk (f := fun p : ℝ × (V → Spin N) =>
    B.rotation (p.1 * g x) (p.2 x).val) ?_ _
  exact B.continuous_rotation.comp ((continuous_fst.mul continuous_const).prodMk
    (continuous_subtypeVal.comp ((continuous_apply x).comp continuous_snd)))

theorem hasDerivAt_flow (B : Generator N) (g : V → ℝ) (σ : V → Spin N) (x : V) (t : ℝ) :
    HasDerivAt (fun r => (flow B g r σ x).val) (g x • B.op (flow B g t σ x).val) t := by
  have h1 : HasDerivAt (fun r => r * g x) (g x) t := by
    simpa using (hasDerivAt_id' t).mul_const (g x)
  exact (B.hasDerivAt_rotation (t * g x) (σ x).val).scomp t h1

/-- The function `F'` is the variation of `F` along the rotation. -/
def Varies (B : Generator N) (g : V → ℝ) (F F' : (V → Spin N) → ℝ) : Prop :=
  ∀ σ t, HasDerivAt (fun r => F (flow B g r σ)) (F' (flow B g t σ)) t

namespace Varies

theorem add (hF : Varies B g F F') (hG : Varies B g G G') :
    Varies B g (fun σ => F σ + G σ) fun σ => F' σ + G' σ := fun σ t => (hF σ t).fun_add (hG σ t)

theorem const_mul (c : ℝ) (hF : Varies B g F F') : Varies B g (fun σ => c * F σ) fun σ => c * F' σ :=
  fun σ t => (hF σ t).const_mul c

theorem mul (hF : Varies B g F F') (hG : Varies B g G G') :
    Varies B g (fun σ => F σ * G σ) fun σ => F' σ * G σ + F σ * G' σ :=
  fun σ t => (hF σ t).fun_mul (hG σ t)

theorem sum {ι : Type*} (s : Finset ι) {F F' : ι → (V → Spin N) → ℝ}
    (hF : ∀ k, Varies B g (F k) (F' k)) :
    Varies B g (fun σ => ∑ k ∈ s, F k σ) fun σ => ∑ k ∈ s, F' k σ :=
  fun σ t => HasDerivAt.fun_sum fun k _ => hF k σ t

theorem coord (B : Generator N) (g : V → ℝ) (v : SpinSpace N) (x : V) :
    Varies B g (coord v x) fun σ => g x * ⟪v, B.op (σ x).val⟫_ℝ := fun σ t => by
  have h1 := (hasDerivAt_const t v).inner ℝ (hasDerivAt_flow B g σ x t)
  refine h1.congr_deriv ?_
  rw [inner_zero_left, add_zero, real_inner_smul_right]

/-- A function of sites which do not move has no variation. -/
theorem of_dependsOn {S : Set V} (hF : DependsOn F S) (hg : ∀ x ∈ S, g x = 0) :
    Varies B g F fun _ => 0 := fun σ t => by
  have h1 (r : ℝ) : F (flow B g r σ) = F σ := hF fun x hx => flow_of_rate_zero (hg x hx) r σ
  simp only [h1]
  exact hasDerivAt_const t _

end Varies

variable [Fintype V]

theorem integral_flow (B : Generator N) (g : V → ℝ) (t : ℝ) (F : (V → Spin N) → ℝ) :
    ∫ σ, F (flow B g t σ) ∂prior V N = ∫ σ, F σ ∂prior V N := by
  let U : (V → Spin N) ≃ₜ (V → Spin N) :=
    Homeomorph.piCongrRight fun x => rotateSpin (B.rotation (t * g x))
  have hU : MeasurePreserving U (prior V N) (prior V N) :=
    measurePreserving_pi (fun _ : V => sphereLaw N) (fun _ => sphereLaw N)
      (f := fun x => rotateSpin (B.rotation (t * g x))) fun _ => rotateSpin_measurePreserving _
  exact hU.integral_comp U.measurableEmbedding F

/-- The variation of the action: the torque of the local fields. -/
def torque (J : V → V → ℝ) (h : V → SpinSpace N) (B : Generator N) (g : V → ℝ)
    (σ : V → Spin N) : ℝ := ∑ x, g x * ⟪force J h (vectors σ) x, B.op (σ x).val⟫_ℝ

theorem continuous_torque : Continuous (torque J h B g) := by
  refine continuous_finsetSum _ fun x _ => continuous_const.mul (Continuous.inner ?_ ?_)
  · exact (continuous_force x).comp Markov.continuous_vectors
  · exact B.op.continuous.comp (continuous_subtypeVal.comp (continuous_apply x))

theorem spins_varies (hJ : ∀ x y, J x y = J y x) (h : V → SpinSpace N) (B : Generator N)
    (g : V → ℝ) : Varies B g (spins J h) (torque J h B g) := fun σ t => by
  let y (r : ℝ) (x : V) : SpinSpace N := (flow B g r σ x).val
  let y' (x : V) : SpinSpace N := g x • B.op (y t x)
  have hy (x : V) : HasDerivAt (fun r => y r x) (y' x) t := hasDerivAt_flow B g σ x t
  have h1 (x z : V) := ((hy x).inner ℝ (hy z)).const_mul (J x z)
  have h2 (x : V) := (hasDerivAt_const t (h x)).inner ℝ (hy x)
  have h3 := ((HasDerivAt.fun_sum fun x (_ : x ∈ Finset.univ) =>
    HasDerivAt.fun_sum fun z (_ : z ∈ Finset.univ) => h1 x z).div_const 2).fun_add
      (HasDerivAt.fun_sum fun x (_ : x ∈ Finset.univ) => h2 x)
  refine h3.congr_deriv ?_
  have e1 : ∑ x, ∑ z, J x z * (⟪y t x, y' z⟫_ℝ + ⟪y' x, y t z⟫_ℝ) =
      2 * ∑ x, ∑ z, J x z * ⟪y t z, y' x⟫_ℝ := by
    simp only [mul_add, Finset.sum_add_distrib, two_mul]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by rw [hJ z x]
    · exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by
        rw [real_inner_comm]
  simp only [inner_zero_left, add_zero]
  rw [e1, mul_div_cancel_left₀ _ two_ne_zero, ← Finset.sum_add_distrib, torque]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [force, inner_add_left, sum_inner, real_inner_smul_left, y', real_inner_smul_right,
    mul_add, Finset.mul_sum]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun z _ => by
    change _ = g x * (J x z * ⟪y t z, B.op (y t x)⟫_ℝ)
    ring

/-- Integration by parts for a rotation with a rate at every site. -/
theorem mean_varies (hJ : ∀ x y, J x y = J y x) (hF : Continuous F) (hF' : Continuous F')
    (hd : Varies B g F F') :
    mean (spins J h) F' + mean (spins J h) (fun σ => F σ * torque J h B g σ) = 0 := by
  have hH := Markov.continuous_spins J h
  have hT := continuous_torque (J := J) (h := h) (B := B) (g := g)
  have hfl := continuous_flow (V := V) B g
  let A (σ : V → Spin N) : ℝ := F σ * Real.exp (spins J h σ)
  let D (σ : V → Spin N) : ℝ := (F' σ + F σ * torque J h B g σ) * Real.exp (spins J h σ)
  have cA : Continuous A := hF.mul hH.rexp
  have cD : Continuous D := (hF'.add (hF.mul hT)).mul hH.rexp
  have h1 := hasDerivAt_integral_compact (μ := prior V N) (fun t σ => A (flow B g t σ))
    (fun t σ => D (flow B g t σ)) (fun t => cA.comp (hfl.comp (continuous_const.prodMk continuous_id)))
    (cD.comp hfl) (fun t σ => by
      refine ((hd σ t).fun_mul (spins_varies hJ h B g σ t).exp).congr_deriv ?_
      simp only [D]
      ring) 0
  have hz := h1.unique ((hasDerivAt_const (0:ℝ) (∫ σ, A σ ∂prior V N)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => integral_flow B g t A))
  simp only [flow_zero] at hz
  rw [← mean_add _ hF' (hF.fun_mul hT) hH]
  exact (congrArg (· / LeeYang.partition (spins J h)) hz).trans (zero_div _)

section Plane

variable {e f : SpinSpace N}

/-- The pairing of two spins under the rotation of the plane of `e` and `f`. -/
def current (e f : SpinSpace N) (x y : V) (σ : V → Spin N) : ℝ :=
  coord f x σ * coord e y σ - coord e x σ * coord f y σ

omit [Fintype V] in
theorem continuous_current (x y : V) : Continuous (current (N := N) e f x y) :=
  ((continuous_coord f x).mul (continuous_coord e y)).sub
    ((continuous_coord e x).mul (continuous_coord f y))

omit [Fintype V] in
theorem current_swap (x y : V) (σ : V → Spin N) : current e f x y σ = -current e f y x σ := by
  simp only [current]
  ring

theorem inner_turnOf (v s : SpinSpace N) :
    ⟪v, (turnOf e f).op s⟫_ℝ = ⟪f, s⟫_ℝ * ⟪e, v⟫_ℝ - ⟪e, s⟫_ℝ * ⟪f, v⟫_ℝ := by
  rw [turnOf_apply, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm e, real_inner_comm f]

variable (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫_ℝ = 0) (hh : ∀ x, ⟪e, h x⟫_ℝ = 0)

omit [Fintype V] in
include he hef in
theorem coord_varies_first (g : V → ℝ) (x : V) :
    Varies (turnOf e f) g (coord e x) fun σ => g x * coord f x σ := by
  have h1 := Varies.coord (turnOf e f) g e x
  simp only [inner_turnOf, real_inner_self_eq_norm_sq, he, real_inner_comm e f, hef] at h1
  simpa [coord] using h1

omit [Fintype V] in
include hf hef in
theorem coord_varies_second (g : V → ℝ) (x : V) :
    Varies (turnOf e f) g (coord f x) fun σ => g x * -coord e x σ := by
  have h1 := Varies.coord (turnOf e f) g f x
  simp only [inner_turnOf, real_inner_self_eq_norm_sq, hf, hef] at h1
  simpa [coord] using h1

include hh in
/-- The torque in the plane of an axis without field. -/
theorem torque_plane (g : V → ℝ) (σ : V → Spin N) : torque J h (turnOf e f) g σ =
    ∑ x, g x * (∑ y, J x y * current e f x y σ - ⟪f, h x⟫_ℝ * coord e x σ) := by
  refine Finset.sum_congr rfl fun x _ => congrArg _ ?_
  rw [force, inner_add_left, sum_inner, inner_turnOf, hh, mul_zero, zero_sub, add_comm]
  simp only [real_inner_smul_left, inner_turnOf]
  rw [sub_eq_add_neg]
  congr 1
  rw [mul_comm]
  rfl

end Plane

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict
end
