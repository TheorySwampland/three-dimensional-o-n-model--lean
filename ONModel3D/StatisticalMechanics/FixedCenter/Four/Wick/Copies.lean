module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Moment
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Green.Factor

/-! Compare the covariance before fixing the radii. Only the scalar precision occurs in the open trail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick

open Finset Function MeasureTheory Filter Stiffness Stiffness.Predict Large.Wick Large.Radial
open LeeYang (prior)
open scoped InnerProductSpace Topology

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+}
  {J : V → V → ℝ} {h : V → SpinSpace N} {B : V → Matrix (Fin N) (Fin N) ℝ}

variable {d : V → ℝ} {τ : Type} [Fintype τ] [DecidableEq τ]
  {G : V × Fin N → V × Fin N → ℝ}

variable (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
  (hd : ∀ y, rate J y < d y) (hB : ∀ x, (B x).PosSemidef)
include hJ hJ0 hd hB


theorem moment_covariance_le (π : τ → V) {S : Finset τ} {i j : τ} (hi : i ∉ S) (hj : j ∉ S)
    (hij : i ≠ j) (u : τ → Fin N → ℝ) (hu : ∀ a, ∑ k, u a k ^ 2 ≤ 1) :
    moment d π S (mass J h (weight B)) * (moment d π S (weighted J h (weight B) fun y =>
        dot (u i) (y (π i)) * dot (u j) (y (π j))) - moment d π S (through J h (weight B) (π i) (π j))) ≤
      moment d π S (weighted J h (weight B) fun y => dot (u i) (y (π i))) *
        moment d π S (weighted J h (weight B) fun y => dot (u j) (y (π j))) := by
  obtain ⟨G,C₀,H,D,hG,hC,hGs,_,hD,hH,hGH,hCD⟩ := Green.factor hJ hJ0 hd hB
  let l : V × Fin N → ℝ := flatten h
  let b := offset π G l
  let C := pullback π G
  let P (a a' : τ) := C₀ (π a) (π a')
  let E₀ := FixedCenter.Large.Wick.expect (tensor (Fin N) J) (fun p => d p.1)
    fun ξ => Real.exp (linear l ξ) * Gaussian.damp B ξ
  let A := (area N / 2) ^ Fintype.card V
  have hA : 0 < A := pow_pos (half_pos area_pos) _
  have key {T : Finset τ} (hT : T ⊆ S) (f : (V → SpinSpace N) → ℝ) (X : Finset (τ ⊕ τ))
      (hX : ∀ σ ξ, ∏ s ∈ X, dot (reading S u σ (base s)) (gather ξ (π (base s))) =
        (∏ a ∈ T, dot (reading S u σ a) (gather ξ (π a)) ^ 2) * f (gather ξ)) :
      Tensor.moments S u b C X * E₀ = A * moment d π T (weighted J h (weight B) f) :=
    moments_amplitude hJ hJ0 hd hB hG hGs π hT u f X hX
  have hread {a : τ} (ha : a ∉ S) (σ) : reading S u σ a = u a := by rw [reading, ite_eq_right ha]
  have hsq (T : Finset τ) (σ) (ξ : V × Fin N → ℝ) :
      (∏ a ∈ T, dot (reading S u σ a) (gather ξ (π a))) *
        ∏ a ∈ T, dot (reading S u σ a) (gather ξ (π a)) =
          ∏ a ∈ T, dot (reading S u σ a) (gather ξ (π a)) ^ 2 := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun a _ => (sq _).symm
  have hi' : i ∉ insert j S := by simp [hi, hij]
  have kF {T : Finset τ} (hT : T ⊆ S) : Tensor.moments S u b C (T.disjSum T) * E₀ =
      A * moment d π T (mass J h (weight B)) := by
    rw [← weighted_one]
    exact key hT (fun _ => 1) _ fun σ ξ => by
      rw [prod_disjSum, mul_one, ← hsq]
      rfl
  have kU {a : τ} (ha : a ∉ S) : Tensor.moments S u b C (S.disjSum (insert a S)) * E₀ =
      A * moment d π S (weighted J h (weight B) fun y => dot (u a) (y (π a))) :=
    key subset_rfl (fun y => dot (u a) (y (π a))) _ fun σ ξ => by
      rw [prod_disjSum]
      simp only [base, Sum.elim_inl, Sum.elim_inr, id]
      rw [prod_insert ha, ← hsq, hread ha]
      ring
  have k1 : Tensor.moments S u b C ((insert i S).disjSum (insert j S)) * E₀ =
      A * moment d π S (weighted J h (weight B) fun y => dot (u i) (y (π i)) * dot (u j) (y (π j))) :=
    key subset_rfl (fun y => dot (u i) (y (π i)) * dot (u j) (y (π j))) _ fun σ ξ => by
      rw [prod_disjSum]
      simp only [base, Sum.elim_inl, Sum.elim_inr, id]
      rw [prod_insert hi, prod_insert hj, ← hsq, hread hi, hread hj]
      ring
  have k2 : Tensor.moments S u b C (S.disjSum (insert i (insert j S))) * E₀ =
      A * moment d π S (weighted J h (weight B) fun y => dot (u i) (y (π i)) * dot (u j) (y (π j))) :=
    key subset_rfl (fun y => dot (u i) (y (π i)) * dot (u j) (y (π j))) _ fun σ ξ => by
      rw [prod_disjSum]
      simp only [base, Sum.elim_inl, Sum.elim_inr, id]
      rw [prod_insert hi', prod_insert hj, ← hsq, hread hi, hread hj]
      ring
  have hE₀ : 0 < E₀ := by
    have h1 := kF (empty_subset S)
    have h2 : Tensor.moments S u b C ((∅ : Finset τ).disjSum ∅) = 1 := by
      have h3 : (∅ : Finset τ).disjSum (∅ : Finset τ) = ∅ := by simp
      rw [h3, Tensor.moments]
      simp only [Tensor.pairing, double, matching_empty, avg_const]
    rw [h2, one_mul] at h1
    rw [h1]
    exact mul_pos hA (positive hJ hJ0 hd hB π ∅)
  -- The trail sum is the moment of the open paths.
  let e (a : τ) : V → ℝ := Pi.single (π a) 1
  have hgram (a a' : τ) : gram C₀ (e a) (e a') = P a a' := by
    simp [gram, e, P, Pi.single_apply]
  have kT : trail (fun a a' => 2 * P a a') j (fun T => Tensor.moments S u b C (T.disjSum T)) S i * E₀ =
      A * (2 * moment d π S (through J h (weight B) (π i) (π j))) := by
    have h1 := trail_moment (c := e) (x := π) (j := j) (a := e j) hJ0 hd hC rfl
      (tame_mass (h := h) hB hJ hJ0) (φ := fun y => through J h (weight B) y (π j))
      (fun y => tame_through hB hJ hJ0 y (π j)) (fun y => by
        refine (path_eq (continuous_source (continuous_weight B) (π j)) y).trans (congrArg (sweep y) (funext fun r => ?_))
        refine congrArg (· + _) ?_
        simp [Mark.pin, e, Pi.single_apply]) S (fun s _ => rfl) i
    have h2 : ∑ y, e i y * moment d π S (through J h (weight B) y (π j)) =
        moment d π S (through J h (weight B) (π i) (π j)) := by simp [e, Pi.single_apply]
    rw [h2] at h1
    simp only [hgram] at h1
    rw [← h1]
    have h3 := trail_smul (fun a a' => 2 * P a a') j E₀
      (fun T => Tensor.moments S u b C (T.disjSum T)) S i
    have h4 := trail_smul (fun a a' => 2 * P a a') j A (fun T => moment d π T (mass J h (weight B))) S i
    simp only [smul_eq_mul] at h3 h4
    rw [mul_comm, ← h3, ← h4]
    exact trail_congr_weight hi hj hij (fun _ _ _ _ _ => rfl) fun T hT => by
      rw [mul_comm, kF hT]
  have hF : 0 < Tensor.moments S u b C (S.disjSum S) :=
    pos_of_mul_pos_left (by rw [kF subset_rfl]; exact mul_pos hA (positive hJ hJ0 hd hB π S)) hE₀.le
  have : Nonempty (Fin N) := ⟨⟨0, N.pos⟩⟩
  have main := Tensor.moments_le (S := S) (u := u) (b := b) (C := P) (G := C)
    hi hj hij hu (fun a => H (π a)) (fun a => D (π a))
    (fun a => hD (π a)) (fun a => hH (π a))
    (fun x y => hGH (π x.1,x.2) (π y.1,y.2)) (fun a a' => hCD (π a) (π a')) hF
  have h1 := mul_le_mul_of_nonneg_right main (mul_pos hE₀ hE₀).le
  have e1 : Tensor.moments S u b C (S.disjSum S) * (Tensor.moments S u b C ((insert i S).disjSum (insert j S)) +
      Tensor.moments S u b C (S.disjSum (insert i (insert j S))) -
        trail (fun a a' => 2 * P a a') j (fun T => Tensor.moments S u b C (T.disjSum T)) S i) * (E₀ * E₀) =
      (Tensor.moments S u b C (S.disjSum S) * E₀) * (Tensor.moments S u b C ((insert i S).disjSum (insert j S)) * E₀ +
        Tensor.moments S u b C (S.disjSum (insert i (insert j S))) * E₀ -
          trail (fun a a' => 2 * P a a') j (fun T => Tensor.moments S u b C (T.disjSum T)) S i * E₀) := by ring
  have e2 : 2 * (Tensor.moments S u b C (S.disjSum (insert i S)) * Tensor.moments S u b C (S.disjSum (insert j S))) *
      (E₀ * E₀) = 2 * ((Tensor.moments S u b C (S.disjSum (insert i S)) * E₀) *
        (Tensor.moments S u b C (S.disjSum (insert j S)) * E₀)) := by ring
  rw [e1, e2, kF subset_rfl, k1, k2, kT, kU hi, kU hj] at h1
  have hAA : 0 < 2 * (A * A) := by positivity
  refine le_of_mul_le_mul_left ?_ hAA
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick
end
