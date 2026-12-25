module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Amplitude
public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Comparison
import Mathlib.Tactic

/-! The covariance bound for spherical spins with random amplitudes,
continuity/real-wick.md, lines 51–87. Every quadratic factor is read in random
signs, the resulting scalar moments are matchings, and the trail sums are the
moments of the marked open paths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict

open Finset Function MeasureTheory FixedCenter.Large.Wick FixedCenter.Large.Radial
open LeeYang (prior)
open scoped InnerProductSpace

section Average

variable {τ κ : Type*} [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]

theorem avg_prod {X : Type*} [Fintype X] (g : τ → X → ℝ) :
    avg (fun σ : τ → X => ∏ a, g a (σ a)) = ∏ a, avg (g a) := by
  simp only [avg]
  rw [prod_div_distrib, prod_univ_sum, Fintype.piFinset_univ, Fintype.card_pi]
  push_cast
  rfl

/-- The squares of random linear readings average to the squared lengths. -/
theorem avg_square {S T : Finset τ} (hT : T ⊆ S) (u z : τ → κ → ℝ) :
    avg (fun σ => ∏ a ∈ T, dot (reading S u σ a) (z a) ^ 2) = ∏ a ∈ T, ∑ k, z a k ^ 2 := by
  let g (a : τ) (s : κ → ℤˣ) : ℝ := if a ∈ T then dot (z a) (sign s) ^ 2 else 1
  have h1 (σ : τ → κ → ℤˣ) : ∏ a ∈ T, dot (reading S u σ a) (z a) ^ 2 = ∏ a, g a (σ a) := by
    simp only [g]
    rw [prod_ite_mem, univ_inter]
    refine prod_congr rfl fun a ha => ?_
    rw [reading, ite_eq_left (hT ha)]
    congr 1
    exact sum_congr rfl fun k _ => mul_comm _ _
  simp only [h1]
  rw [avg_prod]
  have h2 (a : τ) : avg (g a) = if a ∈ T then ∑ k, z a k ^ 2 else 1 := by
    simp only [g]
    split_ifs
    · exact avg_dot_sq _
    · exact avg_const 1
  simp only [h2]
  rw [prod_ite_mem, univ_inter]

end Average

variable {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ} {d : V → ℝ}
  {h : V → SpinSpace N} {τ : Type*} [Fintype τ] [DecidableEq τ]

omit [Fintype τ] [DecidableEq τ] in
theorem moment_vacuum_pos (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
    (hd : ∀ y, rate J y < d y) (π : τ → V) (T : Finset τ) : 0 < moment d π T (vacuum J h) := by
  have hc : Continuous fun r : V → ℝ => bell (fun y => -d y) r * (square π T r * vacuum J h r) :=
    (continuous_bell _).mul ((continuous_square π T).mul continuous_vacuum)
  refine integral_pos_of_integrable_nonneg_ne_zero (x := fun _ => 1) hc
    (integrable_moment (tame_vacuum hJ hJ0) hd π T) (fun r => mul_nonneg (bell_pos _ r).le
      (mul_nonneg (prod_nonneg fun _ _ => sq_nonneg _) (vacuum_nonneg r))) ?_
  have h1 : square π T (fun _ => 1) = 1 := by simp [square]
  rw [h1, one_mul]
  exact (mul_pos (bell_pos _ _) (vacuum_pos fun _ => one_ne_zero)).ne'

/-- The moments of the matchings are the integrals over the amplitudes: with random
readings at the slots of `T` the product of the squares averages to the squared
lengths, for one field and one factor `f` which is read outside of `T`. -/
theorem moments_amplitude (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
    (hd : ∀ y, rate J y < d y) {G : V → V → ℝ}
    (hG : ∀ u w : V → ℝ, (∀ x, d x * u x - ∑ y, J x y * u y = w x) → ∀ x, u x = ∑ y, G x y * w y)
    (hGs : ∀ x y, G x y = G y x) (π : τ → V) {S T : Finset τ} (hT : T ⊆ S) (u : τ → Fin N → ℝ)
    (f : (V → SpinSpace N) → ℝ) (X : Finset (τ ⊕ τ))
    (hX : ∀ (σ : τ → Fin N → ℤˣ) (ξ : V × Fin N → ℝ),
      ∏ s ∈ X, dot (reading S u σ (base s)) (gather ξ (π (base s))) =
        (∏ a ∈ T, dot (reading S u σ a) (gather ξ (π a)) ^ 2) * f (gather ξ)) :
    moments S u (fun a k => ∑ y, G (π a) y * flatten h (y, k)) (fun a a' => G (π a) (π a')) X *
        FixedCenter.Large.Wick.expect (tensor (Fin N) J) (fun p => d p.1)
          (fun ξ => Real.exp (linear (flatten h) ξ)) =
      (area N / 2) ^ Fintype.card V * moment d π T (shell J h f) := by
  let l : V × Fin N → ℝ := flatten h
  let c (σ : τ → Fin N → ℤˣ) (s : τ ⊕ τ) : V × Fin N → ℝ :=
    place (π (base s)) (reading S u σ (base s))
  let b (a : τ) (k : Fin N) : ℝ := ∑ y, G (π a) y * l (y, k)
  let C (a a' : τ) : ℝ := G (π a) (π a')
  let d' (p : V × Fin N) : ℝ := d p.1
  let E (f : (V × Fin N → ℝ) → ℝ) : ℝ := FixedCenter.Large.Wick.expect (tensor (Fin N) J) d' f
  have hd' : ∀ p : V × Fin N, rate (tensor (Fin N) J) p < d' p := fun p => by
    rw [rate_tensor]
    exact hd p.1
  let E₀ := E fun ξ => Real.exp (linear l ξ)
  have hE (σ) (X : Finset (τ ⊕ τ)) : E (tilted (c σ) l X) = pairing S u b C σ X * E₀ := by
    have h1 := expect_tilted (tensor_comm hJ) (tensor_nonneg hJ0) hd' (green_tensor hG) (c σ) l
      (fun s t => by
        simp only [c, gram_place_place, hGs (π (base s)),
          mul_comm (reading S u σ (base s) _)]) X
    have h2 : tilted (c σ) l ∅ = fun ξ => Real.exp (linear l ξ) := by
      funext ξ
      simp [tilted]
    rw [h2] at h1
    have e1 : (fun s => gram (tensor (Fin N) G) (c σ s) l) =
        fun s => read (reading S u σ) b (base s) := funext fun s => gram_place G _ _ l
    have e2 : (fun s t => gram (tensor (Fin N) G) (c σ s) (c σ t)) = fun s t =>
        C (base s) (base t) * ∑ k, reading S u σ (base s) k * reading S u σ (base t) k :=
      funext fun s => funext fun t => gram_place_place G _ _ _ _
    rw [e1, e2] at h1
    exact h1
  -- The average over the signs of a product with squares at the slots of `T`.
  let A := (area N / 2) ^ Fintype.card V
  have h1 (σ) (ξ) : tilted (c σ) l X ξ = (∏ a ∈ T, dot (reading S u σ a) (gather ξ (π a)) ^ 2) *
      f (gather ξ) * Real.exp (linear l ξ) := by
    rw [tilted, ← hX]
    refine congrArg (· * _) (prod_congr rfl fun s _ => ?_)
    exact linear_place _ _ ξ
  have h2 : (fun ξ => avg fun σ => tilted (c σ) l X ξ) = fun ξ : V × Fin N → ℝ =>
      (∏ a ∈ T, ∑ k, ξ (π a, k) ^ 2) * f (gather ξ) * Real.exp (linear l ξ) := by
    funext ξ
    have h3 := avg_square hT u fun a => (gather ξ (π a)).ofLp
    have h4 (σ) : tilted (c σ) l X ξ = (f (gather ξ) * Real.exp (linear l ξ)) *
        ∏ a ∈ T, dot (reading S u σ a) (gather ξ (π a)) ^ 2 := by rw [h1]; ring
    simp only [h4]
    rw [avg_const_mul, h3]
    simp only [gather]
    ring
  have ht (σ) := tame_tilted (c σ) l X
  have h5 : Tame (fun _ => 0) fun ξ => avg fun σ => tilted (c σ) l X ξ := by
    have := (Tame.sum (fun _ => le_rfl) univ fun σ _ => ht σ).const_mul
      (Fintype.card (τ → Fin N → ℤˣ) : ℝ)⁻¹
    simpa only [avg, div_eq_inv_mul] using this
  have h6 : moments S u b C X * E₀ = E fun ξ => avg fun σ => tilted (c σ) l X ξ := by
    have h7 : (fun ξ => avg fun σ => tilted (c σ) l X ξ) = fun ξ =>
        (Fintype.card (τ → Fin N → ℤˣ) : ℝ)⁻¹ * ∑ σ, tilted (c σ) l X ξ := by
      funext ξ
      rw [avg, div_eq_inv_mul]
    simp only [E]
    rw [h7, expect_const_mul, expect_sum (tensor_comm hJ) (tensor_nonneg hJ0) hd' _ fun σ _ => ht σ]
    have h8 (σ) : FixedCenter.Large.Wick.expect (tensor (Fin N) J) d' (tilted (c σ) l X) = _ := hE σ X
    simp only [h8]
    rw [moments, avg, ← sum_mul]
    ring
  rw [h6]
  rw [h2] at h5 ⊢
  exact expect_shell hJ hJ0 hd π T h5

/-- The covariance bound under the integral over the amplitudes. The slots in `S`
carry the quadratic factors and the slots `i` and `j` carry linear readings. -/
theorem moment_covariance_le (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
    (hd : ∀ y, rate J y < d y) (π : τ → V) {S : Finset τ} {i j : τ} (hi : i ∉ S) (hj : j ∉ S)
    (hij : i ≠ j) (u : τ → Fin N → ℝ) (hu : ∀ a, ∑ k, u a k ^ 2 ≤ 1) :
    moment d π S (vacuum J h) * (moment d π S (shell J h fun y =>
        dot (u i) (y (π i)) * dot (u j) (y (π j))) - moment d π S (openPath J h (π i) (π j))) ≤
      moment d π S (shell J h fun y => dot (u i) (y (π i))) *
        moment d π S (shell J h fun y => dot (u j) (y (π j))) := by
  obtain ⟨G, hG, L, hL, hLG⟩ := exists_inverse hJ hJ0 hd
  have hGs (x y : V) : G x y = G y x := tendsto_nhds_unique (hLG x y) (by
    simpa only [blend_comm] using hLG y x)
  let l : V × Fin N → ℝ := flatten h
  let b (a : τ) (k : Fin N) : ℝ := ∑ y, G (π a) y * l (y, k)
  let C (a a' : τ) : ℝ := G (π a) (π a')
  let E₀ := FixedCenter.Large.Wick.expect (tensor (Fin N) J) (fun p => d p.1)
    fun ξ => Real.exp (linear l ξ)
  let A := (area N / 2) ^ Fintype.card V
  have hA : 0 < A := pow_pos (half_pos area_pos) _
  have key {T : Finset τ} (hT : T ⊆ S) (f : (V → SpinSpace N) → ℝ) (X : Finset (τ ⊕ τ))
      (hX : ∀ σ ξ, ∏ s ∈ X, dot (reading S u σ (base s)) (gather ξ (π (base s))) =
        (∏ a ∈ T, dot (reading S u σ a) (gather ξ (π a)) ^ 2) * f (gather ξ)) :
      moments S u b C X * E₀ = A * moment d π T (shell J h f) :=
    moments_amplitude hJ hJ0 hd hG hGs π hT u f X hX
  have hread {a : τ} (ha : a ∉ S) (σ) : reading S u σ a = u a := by rw [reading, ite_eq_right ha]
  have hsq (T : Finset τ) (σ) (ξ : V × Fin N → ℝ) :
      (∏ a ∈ T, dot (reading S u σ a) (gather ξ (π a))) *
        ∏ a ∈ T, dot (reading S u σ a) (gather ξ (π a)) =
          ∏ a ∈ T, dot (reading S u σ a) (gather ξ (π a)) ^ 2 := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun a _ => (sq _).symm
  have hi' : i ∉ insert j S := by simp [hi, hij]
  have kF {T : Finset τ} (hT : T ⊆ S) : moments S u b C (T.disjSum T) * E₀ =
      A * moment d π T (vacuum J h) := key hT (fun _ => 1) _ fun σ ξ => by
    rw [prod_disjSum, mul_one, ← hsq]
    rfl
  have kU {a : τ} (ha : a ∉ S) : moments S u b C (S.disjSum (insert a S)) * E₀ =
      A * moment d π S (shell J h fun y => dot (u a) (y (π a))) :=
    key subset_rfl (fun y => dot (u a) (y (π a))) _ fun σ ξ => by
      rw [prod_disjSum]
      simp only [base, Sum.elim_inl, Sum.elim_inr, id]
      rw [prod_insert ha, ← hsq, hread ha]
      ring
  have k1 : moments S u b C ((insert i S).disjSum (insert j S)) * E₀ =
      A * moment d π S (shell J h fun y => dot (u i) (y (π i)) * dot (u j) (y (π j))) :=
    key subset_rfl (fun y => dot (u i) (y (π i)) * dot (u j) (y (π j))) _ fun σ ξ => by
      rw [prod_disjSum]
      simp only [base, Sum.elim_inl, Sum.elim_inr, id]
      rw [prod_insert hi, prod_insert hj, ← hsq, hread hi, hread hj]
      ring
  have k2 : moments S u b C (S.disjSum (insert i (insert j S))) * E₀ =
      A * moment d π S (shell J h fun y => dot (u i) (y (π i)) * dot (u j) (y (π j))) :=
    key subset_rfl (fun y => dot (u i) (y (π i)) * dot (u j) (y (π j))) _ fun σ ξ => by
      rw [prod_disjSum]
      simp only [base, Sum.elim_inl, Sum.elim_inr, id]
      rw [prod_insert hi', prod_insert hj, ← hsq, hread hi, hread hj]
      ring
  have hE₀ : 0 < E₀ := by
    have h1 := kF (empty_subset S)
    have h2 : moments S u b C ((∅ : Finset τ).disjSum ∅) = 1 := by
      have h3 : (∅ : Finset τ).disjSum (∅ : Finset τ) = ∅ := by simp
      rw [h3, moments]
      simp only [pairing, double, matching_empty, avg_const]
    rw [h2, one_mul] at h1
    rw [h1]
    exact mul_pos hA (moment_vacuum_pos hJ hJ0 hd π ∅)
  -- The trail sum is the moment of the open paths.
  let e (a : τ) : V → ℝ := Pi.single (π a) 1
  have hgram (a a' : τ) : gram G (e a) (e a') = C a a' := by
    simp [gram, e, C, Pi.single_apply]
  have kT : trail (fun a a' => 2 * C a a') j (fun T => moments S u b C (T.disjSum T)) S i * E₀ =
      A * (2 * moment d π S (openPath J h (π i) (π j))) := by
    have h1 := trail_moment (c := e) (x := π) (j := j) (a := e j) hJ0 hd hG rfl
      (tame_vacuum (N := N) (h := h) hJ hJ0) (φ := fun y => openPath J h y (π j))
      (fun y => tame_openPath hJ hJ0 y (π j)) (fun y => by
        refine (path_eq (continuous_pin_vacuum (π j)) y).trans (congrArg (sweep y) (funext fun r => ?_))
        refine congrArg (· + _) ?_
        simp [Mark.pin, e, Pi.single_apply]) S (fun s _ => rfl) i
    have h2 : ∑ y, e i y * moment d π S (openPath J h y (π j)) =
        moment d π S (openPath J h (π i) (π j)) := by simp [e, Pi.single_apply]
    rw [h2] at h1
    simp only [hgram] at h1
    rw [← h1]
    have h3 := trail_smul (fun a a' => 2 * C a a') j E₀
      (fun T => moments S u b C (T.disjSum T)) S i
    have h4 := trail_smul (fun a a' => 2 * C a a') j A (fun T => moment d π T (vacuum J h)) S i
    simp only [smul_eq_mul] at h3 h4
    rw [mul_comm, ← h3, ← h4]
    exact trail_congr_weight hi hj hij (fun _ _ _ _ _ => rfl) fun T hT => by
      rw [mul_comm, kF hT]
  have hF : 0 < moments S u b C (S.disjSum S) :=
    pos_of_mul_pos_left (by rw [kF subset_rfl]; exact mul_pos hA (moment_vacuum_pos hJ hJ0 hd π S)) hE₀.le
  have : Nonempty (Fin N) := ⟨⟨0, N.pos⟩⟩
  have main := moments_le (S := S) (u := u) (b := b) (C := C) hi hj hij hu
    (L := fun n => (L n).map fun y a => y (π a)) (fun n y hy a => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact hL n z hz _) (fun a a' => by
        have e1 (M : List (V → ℝ)) : blend (M.map fun y a => y (π a)) a a' = blend M (π a) (π a') := by
          induction M with
          | nil => rfl
          | cons y M ih => simp only [List.map_cons, blend, ih]
        simp only [e1]
        exact hLG _ _) hF
  have h1 := mul_le_mul_of_nonneg_right main (mul_pos hE₀ hE₀).le
  have e1 : moments S u b C (S.disjSum S) * (moments S u b C ((insert i S).disjSum (insert j S)) +
      moments S u b C (S.disjSum (insert i (insert j S))) -
        trail (fun a a' => 2 * C a a') j (fun T => moments S u b C (T.disjSum T)) S i) * (E₀ * E₀) =
      (moments S u b C (S.disjSum S) * E₀) * (moments S u b C ((insert i S).disjSum (insert j S)) * E₀ +
        moments S u b C (S.disjSum (insert i (insert j S))) * E₀ -
          trail (fun a a' => 2 * C a a') j (fun T => moments S u b C (T.disjSum T)) S i * E₀) := by ring
  have e2 : 2 * (moments S u b C (S.disjSum (insert i S)) * moments S u b C (S.disjSum (insert j S))) *
      (E₀ * E₀) = 2 * ((moments S u b C (S.disjSum (insert i S)) * E₀) *
        (moments S u b C (S.disjSum (insert j S)) * E₀)) := by ring
  rw [e1, e2, kF subset_rfl, k1, k2, kT, kU hi, kU hj] at h1
  have hAA : 0 < 2 * (A * A) := by positivity
  refine le_of_mul_le_mul_left ?_ hAA
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict
end
