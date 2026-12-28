module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail.Hold
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-! The propagator sums all finite physical paths before the next stop.
The bound on the nth power is factorial in the number of jumps,
irrespective of the interaction strength and the number of returns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail

open NonGaussian.Bridge

abbrev Column (V : Type) := V → Weight V

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (g : NonGaussian.Bridge.Graph V E)

def jumpLinear : Column V →ₗ[ℝ] Column V where
  toFun F x := ∑ y, g.jump x y • hold x (F y)
  map_add' F G := by
    funext x
    simp only [Pi.add_apply,map_add,smul_add,Finset.sum_add_distrib]
  map_smul' c F := by
    funext x
    simp only [RingHom.id_apply,Pi.smul_apply,map_smul,Finset.smul_sum,smul_comm _ c]

theorem jumpLinear_apply (F : Column V) (x : V) :
    jumpLinear g F x = ∑ y, g.jump x y • hold x (F y) := rfl

theorem jumpLinear_mono : Monotone (jumpLinear g) := by
  intro F G h x q
  change jumpLinear g F x q ≤ jumpLinear g G x q
  simp only [jumpLinear_apply,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (hold_mono x (h y) q) (g.jump_nonneg x y)

private theorem jump_bound {F : Column V} {C : ℝ} (n : ℕ) (hC : 0 ≤ C)
    (hf : ∀ x (q : Radius V), F x q ≤ tailBound g C n q.val) (x : V) (q : Radius V) :
    jumpLinear g F x q ≤ tailBound g C (n+1) q.val := by
  let T : C(V → ℝ,ℝ) := ⟨_,continuous_tailBound g C n⟩
  have he : F ≤ fun _ => cut T := hf
  refine (jumpLinear_mono g he x q).trans ?_
  change jumpLinear g (fun _ => cut T) x q ≤ _
  simp only [jumpLinear_apply,hold_cut,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    smul_eq_mul,cut_apply]
  exact tailBound_step g hC n q.property.1 x

private theorem jump_abs_bound {F : Column V} {C : ℝ} (n : ℕ) (hC : 0 ≤ C)
    (hf : ∀ x (q : Radius V), ‖F x q‖ ≤ tailBound g C n q.val) (x : V) (q : Radius V) :
    ‖jumpLinear g F x q‖ ≤ tailBound g C (n+1) q.val := by
  rw [Real.norm_eq_abs]
  simp only [Real.norm_eq_abs] at hf
  refine abs_le'.mpr ⟨jump_bound g n hC (fun x q => (le_abs_self _).trans (hf x q)) x q,?_⟩
  have hb : ∀ x (q : Radius V), (-F) x q ≤ tailBound g C n q.val :=
    fun x q => (neg_le_abs _).trans (hf x q)
  simpa only [map_neg,Pi.neg_apply,ContinuousMap.neg_apply] using jump_bound g n hC hb x q

private theorem initial_bound (F : Column V) (x : V) (q : Radius V) :
    ‖F x q‖ ≤ tailBound g ‖F‖ 0 q.val := by
  rw [tailBound_zero]
  exact ((F x).norm_coe_le_norm q).trans (norm_le_pi_norm _ x)

private theorem column_bound {F : Column V} {C : ℝ} (n : ℕ) (hC : 0 ≤ C)
    (hf : ∀ x (q : Radius V), ‖F x q‖ ≤ tailBound g C n q.val) :
    ‖F‖ ≤ tailBound g 1 n 1 * C := by
  have hp := mul_nonneg (tailBound_nonneg g zero_le_one n zero_le_one) hC
  refine (pi_norm_le_iff_of_nonneg hp).mpr fun x => (ContinuousMap.norm_le _ hp).mpr fun q =>
    (hf x q).trans ?_
  have he : g.maxRate * ∑ i, q.val i ≤ g.maxRate * ∑ i, (1:V → ℝ) i :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => q.property.2 i) g.maxRate_nonneg
  have hq : 0 ≤ g.maxRate * ∑ i, q.val i :=
    mul_nonneg g.maxRate_nonneg (Finset.sum_nonneg fun i _ => q.property.1 i)
  unfold tailBound
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hq he n) hC) (Nat.cast_nonneg _)).trans_eq (by ring)

theorem jump_norm (F : Column V) : ‖jumpLinear g F‖ ≤ tailBound g 1 1 1 * ‖F‖ :=
  column_bound g 1 (norm_nonneg F) (jump_abs_bound g 0 (norm_nonneg F) (initial_bound g F))

def step : Column V →L[ℝ] Column V :=
  (jumpLinear g).mkContinuous (tailBound g 1 1 1) (jump_norm g)

theorem step_apply (F : Column V) (x : V) :
    step g F x = ∑ y, g.jump x y • hold x (F y) := rfl

theorem step_mono : Monotone (step g) := jumpLinear_mono g

theorem step_pow_bound (n : ℕ) : ‖step g ^ n‖ ≤ tailBound g 1 n 1 := by
  refine (step g ^ n).opNorm_le_bound (tailBound_nonneg g zero_le_one n zero_le_one)
    fun F => column_bound g n (norm_nonneg F) ?_
  induction n with
  | zero => exact initial_bound g F
  | succ n ih =>
    rw [pow_succ']
    exact jump_abs_bound g n (norm_nonneg F) ih

theorem step_sum : Summable fun n : ℕ => step g ^ n := by
  refine Summable.of_norm_bounded (f := fun n : ℕ => step g ^ n)
    (g := fun n => tailBound g 1 n 1) ?_ (step_pow_bound g)
  simp only [tailBound,one_mul]
  exact Real.summable_pow_div_factorial _

def paths : Column V →L[ℝ] Column V := ∑' n : ℕ, step g ^ n

theorem paths_eq (F G : Column V) : paths g F = G ↔ G = F + step g G := by
  let _ : IsTopologicalRing (Column V →L[ℝ] Column V) :=
    NonUnitalSeminormedRing.toIsTopologicalRing (α := Column V →L[ℝ] Column V)
  have hl : (1 - step g) * paths g = 1 := (step_sum g).one_sub_mul_tsum_pow
  have hr : paths g * (1 - step g) = 1 := (step_sum g).tsum_pow_mul_one_sub
  constructor
  · rintro rfl
    exact sub_eq_iff_eq_add.mp (congrArg (fun L : Column V →L[ℝ] Column V => L F) hl)
  · intro he
    have ht : F = (1 - step g) G := (eq_sub_iff_add_eq.mpr he.symm)
    rw [ht]
    exact congrArg (fun L : Column V →L[ℝ] Column V => L G) hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail
end
