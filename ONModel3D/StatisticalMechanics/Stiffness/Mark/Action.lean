module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Flux
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Kernel
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! The finite graph of unit vectors in arbitrary field vectors. The exponent
splits into the Ising exponent of the coordinates on one axis and the exponent
of the remaining components. Changing the signs of these coordinates preserves
the reference measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark

open Function MeasureTheory
open LeeYang (prior mean)
open FixedCenter.Large.Response (scale slope)
open FixedCenter.Large.Wick (signed energy)
open PhaseDiagram (rotateSpin rotateSpin_measurePreserving)
open scoped InnerProductSpace ContDiff

variable {V : Type*} {N : ℕ+} {J : V → V → ℝ} {H : V → SpinSpace N}
  {p q y : SpinSpace N}

/-- The vectors of a spin configuration. -/
def vectors (σ : V → Spin N) : V → SpinSpace N := fun i => (σ i).val

theorem continuous_vectors : Continuous (vectors (V := V) (N := N)) :=
  continuous_pi fun i => continuous_subtypeVal.comp (continuous_apply i)

/-- The coordinates along a vector. -/
def along (v : SpinSpace N) (x : V → SpinSpace N) (i : V) : ℝ := ⟪v, x i⟫_ℝ

theorem contDiff_along [Fintype V] {n : ℕ∞ω} (v : SpinSpace N) :
    ContDiff ℝ n (along (V := V) v) :=
  contDiff_pi.mpr fun i => contDiff_const.inner ℝ
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => SpinSpace N) i).contDiff

theorem continuous_along (v : SpinSpace N) : Continuous (along (V := V) v) :=
  continuous_pi fun i => continuous_const.inner (𝕜 := ℝ) (continuous_apply i)

/-- Remove the component along a unit vector. -/
def drop (p : SpinSpace N) (x : V → SpinSpace N) (i : V) : SpinSpace N := x i - ⟪p, x i⟫_ℝ • p

theorem continuous_drop (p : SpinSpace N) : Continuous (drop (V := V) p) :=
  continuous_pi fun i => (continuous_apply i).sub
    ((continuous_const.inner (𝕜 := ℝ) (continuous_apply i)).smul continuous_const)

theorem inner_split (hp : ‖p‖ = 1) (v w : SpinSpace N) :
    ⟪v, w⟫_ℝ = ⟪p, v⟫_ℝ * ⟪p, w⟫_ℝ + ⟪v - ⟪p, v⟫_ℝ • p, w - ⟪p, w⟫_ℝ • p⟫_ℝ := by
  have h : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h,
    real_inner_comm p v]
  ring

variable [Fintype V]

/-- The exponent of the finite graph. Every edge is counted twice with half its
coupling, and each site has its own field vector. -/
def action (J : V → V → ℝ) (H x : V → SpinSpace N) : ℝ :=
  (∑ i, ∑ j, J i j * ⟪x i, x j⟫_ℝ) / 2 + ∑ i, ⟪H i, x i⟫_ℝ

/-- The exponent as a function of the spins. -/
def spinAction (J : V → V → ℝ) (H : V → SpinSpace N) (σ : V → Spin N) : ℝ := action J H (vectors σ)

theorem contDiff_action {n : ℕ∞ω} (J : V → V → ℝ) (H : V → SpinSpace N) :
    ContDiff ℝ n (action J H) := by
  have h (i : V) : ContDiff ℝ n fun x : V → SpinSpace N => x i :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => SpinSpace N) i).contDiff
  unfold action
  exact ((ContDiff.sum fun i _ => ContDiff.sum fun j _ => contDiff_const.mul
    ((h i).inner ℝ (h j))).div_const 2).add (ContDiff.sum fun i _ => contDiff_const.inner ℝ (h i))

theorem continuous_action : Continuous (action J H) := (contDiff_action (n := 0) J H).continuous

theorem continuous_spinAction : Continuous (spinAction J H) :=
  continuous_action.comp continuous_vectors

/-- The exponent splits along a unit axis. -/
theorem action_split (hp : ‖p‖ = 1) (x : V → SpinSpace N) : action J H x =
    energy J (along p x) + ∑ i, along p H i * along p x i + action J H (drop p x) := by
  have h0 : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have h1 (i : V) : ⟪H i, x i⟫_ℝ = along p H i * along p x i + ⟪H i, drop p x i⟫_ℝ := by
    simp only [along, drop, inner_sub_right, real_inner_smul_right, real_inner_comm p (H i)]
    ring
  have h2 (i j : V) : J i j * ⟪x i, x j⟫_ℝ = J i j * (along p x i * along p x j) +
      J i j * ⟪drop p x i, drop p x j⟫_ℝ := by
    rw [inner_split hp (x i) (x j), mul_add]
    rfl
  simp only [action, energy, h1, h2, Finset.sum_add_distrib]
  ring

/-- Change the signs of the coordinates along `p`. -/
def mirror (p : SpinSpace N) (s : V → ℤˣ) (σ : V → Spin N) (i : V) : Spin N :=
  rotateSpin (if s i = 1 then .refl ℝ _ else (ℝ ∙ p)ᗮ.reflection) (σ i)

omit [Fintype V] in
theorem mirror_val (hp : ‖p‖ = 1) (s : V → ℤˣ) (σ : V → Spin N) (i : V) :
    (mirror p s σ i).val =
      (σ i).val - ⟪p, (σ i).val⟫_ℝ • p + (((s i : ℤ) : ℝ) * ⟪p, (σ i).val⟫_ℝ) • p := by
  rcases Int.units_eq_one_or (s i) with h | h
  · change (if s i = 1 then LinearIsometryEquiv.refl ℝ (SpinSpace N) else _) (σ i).val = _
    simp [h]
  · change (if s i = 1 then LinearIsometryEquiv.refl ℝ (SpinSpace N) else
      (ℝ ∙ p)ᗮ.reflection) (σ i).val = _
    have h1 : ¬ s i = 1 := by rw [h]; decide
    rw [ite_eq_right h1, Submodule.reflection_orthogonal_apply,
      Submodule.reflection_singleton_apply, hp, h]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, one_pow, neg_mul, one_mul,
      RCLike.ofReal_one, div_one]
    module

omit [Fintype V] in
theorem along_mirror (hp : ‖p‖ = 1) (s : V → ℤˣ) (σ : V → Spin N) :
    along p (vectors (mirror p s σ)) = signed s (along p (vectors σ)) := by
  funext i
  have h0 : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  simp only [along, vectors, mirror_val hp, inner_add_right, inner_sub_right,
    real_inner_smul_right, h0, signed]
  ring

omit [Fintype V] in
theorem drop_mirror (hp : ‖p‖ = 1) (s : V → ℤˣ) (σ : V → Spin N) :
    drop p (vectors (mirror p s σ)) = drop p (vectors σ) := by
  funext i
  have h := congrFun (along_mirror hp s σ) i
  simp only [along, signed] at h
  rw [drop, h, vectors, mirror_val hp]
  simp only [drop, vectors, add_sub_cancel_right]

theorem integral_mirror (p : SpinSpace N) (s : V → ℤˣ) (F : (V → Spin N) → ℝ) :
    ∫ σ, F (mirror p s σ) ∂prior V N = ∫ σ, F σ ∂prior V N := by
  let U : (V → Spin N) ≃ₜ (V → Spin N) := Homeomorph.piCongrRight fun i =>
    rotateSpin (if s i = 1 then .refl ℝ _ else (ℝ ∙ p)ᗮ.reflection)
  have hU : MeasurePreserving U (prior V N) (prior V N) :=
    measurePreserving_pi (fun _ : V => sphereLaw N) (fun _ => sphereLaw N)
      (f := fun i => rotateSpin (if s i = 1 then .refl ℝ _ else (ℝ ∙ p)ᗮ.reflection))
        fun i => rotateSpin_measurePreserving _
  exact hU.integral_comp U.measurableEmbedding F

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark
end
