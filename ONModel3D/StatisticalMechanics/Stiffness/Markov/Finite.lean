module

public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Screen
public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Prediction
import Mathlib.Tactic

/-! On a finite graph the mean conditional covariance of two separate readings,
given an obstacle, is bounded by the predictions of single spins from further
pieces which close the obstacle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov

open Function MeasureTheory LeeYang LayerBridge.Capacity
open Predict (vacuum openKernel coord avoidKernel)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ}
  {h : V → SpinSpace N} {S A B U : Finset V} {e : SpinSpace N} {W : Set V}

/-- The pieces `T` close the obstacle `S` between the neighbors of `A` and of `B`. -/
structure Screened {κ : Type} (J : V → V → ℝ) (S A B U : Finset V) (T : κ → Finset V) (W : Set V) :
    Prop where
  union : U = S ∪ A ∪ B
  left : Disjoint A S
  right : Disjoint B S
  separate : Disjoint B A
  bond : ∀ x ∈ A, ∀ z ∈ B, J x z = 0
  near : ∀ x ∉ U, (∃ z ∈ A, J x z ≠ 0) → x ∈ W
  far : ∀ x ∉ U, (∃ z ∈ B, J x z ≠ 0) → x ∉ W
  close : ∀ x ∈ W, ∀ y ∉ W, J x y ≠ 0 → (x ∈ S ∨ ∃ k, x ∈ T k) ∨ (y ∈ S ∨ ∃ k, y ∈ T k)

omit [Fintype V] in
private theorem exists_of_load {x : V} (h : load J U A x ≠ 0) :
    x ∉ U ∧ ∃ z ∈ A, J x z ≠ 0 := by
  by_cases hx : x ∈ U
  · simp [load,hx] at h
  · refine ⟨hx,?_⟩
    by_contra hn
    push Not at hn
    exact h (by simp only [load,ite_eq_right hx]; exact Finset.sum_eq_zero hn)

/-- A factor which reads the prescribed spins leaves the reading. -/
theorem moment_mul {K : (V → Spin N) → ℝ} (hK : DependsOn K (S : Set V)) (ξ : V → Spin N) :
    moment J h S K ξ = K ξ * moment J h S (fun _ => 1) ξ := by
  rw [← Predict.given_of_dependsOn (J := J) (h := h) hK ξ,Predict.given,
    div_mul_cancel₀ _ (moment_one_pos J h S ξ).ne']

private theorem mean_eq_moment {K : (V → Spin N) → ℝ} (hK : Continuous K) :
    mean (spins J h) K = (∫ ξ, moment J h S K ξ ∂prior V N) / partition (spins J h) := by
  rw [integral_moment J h S hK]
  rfl

private theorem overlap_eq_integral {F G : (V → Spin N) → ℝ} (hF : Continuous F)
    (hG : Continuous G) : Predict.overlap J h S F G =
      (∫ ξ, moment J h S F ξ * moment J h S G ξ / moment J h S (fun _ => 1) ξ ∂prior V N) /
        partition (spins J h) := by
  rw [Predict.overlap,mean_eq_moment (S := S) ((Predict.continuous_given S hF).fun_mul
    (Predict.continuous_given S hG))]
  refine congrArg (· / _) (integral_congr_ae (.of_forall fun ξ => ?_))
  have hd : DependsOn (fun σ => Predict.given J h S F σ * Predict.given J h S G σ) (S : Set V) :=
    fun _ _ he => congrArg₂ (· * ·) (Predict.given_dependsOn S F he) (Predict.given_dependsOn S G he)
  have hz := (moment_one_pos J h S ξ).ne'
  refine (moment_mul hd ξ).trans ?_
  simp only [Predict.given]
  field_simp

/-- The mean kernel in the field of the spins of `U` is the weight of the avoiding paths. -/
private theorem mean_openKernel (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) {i : V}
    (hi : i ∉ U) (j : V) : mean (spins J h) (fun σ =>
      openKernel (off J (U : Set V)) (rest J h U (vectors σ)) i j) = avoidKernel J h U i j := by
  have hK : Continuous fun σ : V → Spin N =>
      openKernel (off J (U : Set V)) (rest J h U (vectors σ)) i j :=
    (continuous_openKernel (off_nonneg hJ0 _) i j).comp
      ((continuous_rest J h U).comp continuous_vectors)
  have hd : DependsOn (fun σ : V → Spin N =>
      openKernel (off J (U : Set V)) (rest J h U (vectors σ)) i j) (U : Set V) := by
    intro σ τ he
    have h₁ : rest J h U (vectors σ) = rest J h U (vectors τ) := by
      funext x
      unfold rest
      split_ifs
      · rfl
      · exact congrArg (h x + ·) (Finset.sum_congr rfl fun z hz => by
          rw [vectors,vectors,he z (Finset.mem_coe.mpr hz)])
    simp only [h₁]
  have hz : partition (spins J h) ≠ 0 := (LeeYang.partition_pos (continuous_spins _ _)).ne'
  rw [mean_eq_moment (S := U) hK]
  simp only [moment_mul hd]
  have h₁ := Predict.integral_openKernel (h := h) hJ hi j
  rw [Predict.vacuum_one,Predict.energyOf_eq_spins] at h₁
  simp only [mul_comm (moment J h U _ _)] at h₁
  rw [h₁,mul_div_cancel_left₀ _ hz]

private theorem avoidKernel_le_sum {κ : Type} [Fintype κ] {T : κ → Finset V}
    (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) (he : ‖e‖ = 1)
    (heh : ∀ x, ⟪e,h x⟫_ℝ = 0) {x y : V} (hx : x ∈ W) (hy : y ∉ W)
    (hc : ∀ x ∈ W, ∀ y ∉ W, J x y ≠ 0 → (x ∈ U ∨ ∃ k, x ∈ T k) ∨ (y ∈ U ∨ ∃ k, y ∈ T k)) :
    avoidKernel J h U x y ≤ ∑ k, Predict.overlap J h (T k) (coord e x) (coord e y) := by
  have h₁ := avoiding_le (W := W) (S := (U : Set V)) (T := fun k => (T k : Set V))
    (Predict.continuous_pin_vacuum (J := J) (h := h) y) hJ0 (Predict.pin_vacuum_nonneg y)
    (fun z hz r => ite_eq_right (by rintro rfl; exact hy hz)) hc hx 1
  refine (div_le_div_of_nonneg_right h₁ (Predict.vacuum_nonneg 1)).trans ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [sub_div]
  exact (Predict.overlap_mem hJ he heh hJ0 (T k) x y).1

theorem finite_screen {κ : Type} [Fintype κ] {T : κ → Finset V} (hJ : ∀ x y, J x y = J y x)
    (hJ0 : ∀ x y, 0 ≤ J x y) (he : ‖e‖ = 1) (heh : ∀ x, ⟪e,h x⟫_ℝ = 0)
    (hs : Screened J S A B U T W) {F G : (V → Spin N) → ℝ} {a b : ℝ} (hF : Continuous F)
    (hG : Continuous G) (hFd : DependsOn F (A : Set V)) (hGd : DependsOn G (B : Set V))
    (ha : ∀ σ, |F σ| ≤ a) (hb : ∀ σ, |G σ| ≤ b) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    |mean (spins J h) (fun σ => F σ * G σ) - Predict.overlap J h S F G| ≤
      2 * a * b * cost J U A B * ∑ x, ∑ y, load J U A x * load J U B y *
        ∑ k, Predict.overlap J h (T k) (coord e x) (coord e y) := by
  have hz : ∀ x ∉ U, (∀ z ∈ A, J x z = 0) ∨ ∀ z ∈ B, J x z = 0 := by
    intro x hx
    by_contra hn
    push Not at hn
    exact hs.far x hx hn.2 (hs.near x hx hn.1)
  have hZ : 0 < partition (spins J h) := LeeYang.partition_pos (continuous_spins J h)
  have hc : 0 ≤ 2 * a * b * cost J U A B := by unfold cost; positivity
  have hoff : ∀ x y, off J (U : Set V) x y = off J (U : Set V) y x := fun x y => by
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp [off,hx,hy,hJ x y]
  have h₀ := conditional_le (h := h) hJ hJ0 (Predict.hasPathBound hoff (off_nonneg hJ0 _)) hs.union
    hs.left hs.right hs.separate hs.bond hz hF hG hFd hGd ha hb
  have h₁ : mean (spins J h) (bridge J h U A B) =
      ∑ x, ∑ y, load J U A x * load J U B y * mean (spins J h) (fun σ =>
        openKernel (off J (U : Set V)) (rest J h U (vectors σ)) x y) := by
    have hk (x y : V) : Continuous fun σ : V → Spin N => load J U A x * load J U B y *
        openKernel (off J (U : Set V)) (rest J h U (vectors σ)) x y :=
      continuous_const.mul ((continuous_openKernel (off_nonneg hJ0 _) x y).comp
        ((continuous_rest J h U).comp continuous_vectors))
    refine (Predict.mean_sum Finset.univ fun x => continuous_finsetSum _ fun y _ => hk x y).trans ?_
    refine Finset.sum_congr rfl fun x _ => (Predict.mean_sum Finset.univ fun y => hk x y).trans ?_
    exact Finset.sum_congr rfl fun y _ => mean_const_mul _ _ _
  rw [overlap_eq_integral hF hG,mean,← sub_div,abs_div,abs_of_pos hZ]
  refine (div_le_div_of_nonneg_right h₀ hZ.le).trans ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  change mean (spins J h) (bridge J h U A B) ≤ _
  rw [h₁]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  by_cases hx : load J U A x = 0
  · simp [hx]
  by_cases hy : load J U B y = 0
  · simp [hy]
  obtain ⟨hxU,hxA⟩ := exists_of_load hx
  obtain ⟨hyU,hyB⟩ := exists_of_load hy
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (load_nonneg hJ0 U A x) (load_nonneg hJ0 U B y))
  rw [mean_openKernel hJ hJ0 hxU y]
  have hSU : S ⊆ U := fun z hz => by simp [hs.union,hz]
  exact avoidKernel_le_sum hJ hJ0 he heh (hs.near x hxU hxA) (hs.far y hyU hyB)
    fun z hz w hw hj => (hs.close z hz w hw hj).imp (Or.imp_left fun h => hSU h)
      (Or.imp_left fun h => hSU h)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov
end
