module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Growth
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Order
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Gaussian
import Mathlib.Tactic

/-! Gaussian vectors with a real field, continuity/real-wick.md, lines 51–76. The
coordinates of all vectors form one scalar model with the coupling repeated in
every coordinate. The field only shifts the means of the linear forms, and the
moments of products of linear forms are matchings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict

open Finset Function MeasureTheory FixedCenter.Large.Wick

section Scalar

variable {W : Type*} [Fintype W] [DecidableEq W] {ι : Type*} [DecidableEq ι] {J G : W → W → ℝ}
  {d : W → ℝ}

omit [DecidableEq W] in
/-- The exponential of a linear form has small growth. -/
theorem tame_exp_linear (l : W → ℝ) : Tame (fun _ => 0) fun ξ => Real.exp (linear l ξ) := by
  classical
  have h (S : Finset W) : Tame (fun _ => 0) fun ξ : W → ℝ => Real.exp (∑ y ∈ S, |l y| * |ξ y|) := by
    induction S using Finset.induction_on with
    | empty => simpa using Tame.const (fun _ => le_rfl) 1
    | insert y S hy ih =>
      simp only [sum_insert hy, Real.exp_add]
      exact tame_exp_abs ih y _
  refine (h univ).of_abs_le (continuous_linear l).rexp fun ξ => ?_
  rw [Real.abs_exp, Real.abs_exp]
  refine Real.exp_le_exp.mpr (sum_le_sum fun y _ => ?_)
  rw [← abs_mul]
  exact le_abs_self _

/-- The product of linear forms in the field `l`. -/
def tilted (c : ι → W → ℝ) (l : W → ℝ) (T : Finset ι) (ξ : W → ℝ) : ℝ :=
  (∏ s ∈ T, linear (c s) ξ) * Real.exp (linear l ξ)

omit [DecidableEq W] [DecidableEq ι] in
theorem tame_tilted (c : ι → W → ℝ) (l : W → ℝ) (T : Finset ι) :
    Tame (fun _ => 0) (tilted c l T) := tame_prod_mul (fun _ => le_rfl) (tame_exp_linear l) c T

theorem hasDerivAt_tilted (c : ι → W → ℝ) (l : W → ℝ) (T : Finset ι) (i : W) (ξ : W → ℝ) :
    HasDerivAt (fun t => tilted c l T (update ξ i t))
      (∑ t ∈ T, c t i * tilted c l (T.erase t) ξ + l i * tilted c l T ξ) (ξ i) := by
  have h1 := HasDerivAt.fun_finsetProd (u := T) (f := fun s t => linear (c s) (update ξ i t))
    (f' := fun s => c s i) (x := ξ i) fun s _ => hasDerivAt_linear (c s) ξ i _
  have h := h1.fun_mul (hasDerivAt_linear l ξ i (ξ i)).exp
  simp only [update_eq_self] at h
  refine h.congr_deriv ?_
  simp only [tilted]
  rw [sum_mul]
  congr 1
  · refine sum_congr rfl fun s _ => ?_
    rw [smul_eq_mul]
    ring
  · ring

/-- Moments of products of linear forms in a real field are matchings. -/
theorem expect_tilted (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
    (hd : ∀ y, rate J y < d y)
    (hG : ∀ u w : W → ℝ, (∀ x, d x * u x - ∑ y, J x y * u y = w x) → ∀ x, u x = ∑ y, G x y * w y)
    (c : ι → W → ℝ) (l : W → ℝ) (hC : ∀ s t, gram G (c s) (c t) = gram G (c t) (c s)) (T : Finset ι) :
    expect J d (tilted c l T) = matching (fun s => gram G (c s) l) (fun s t => gram G (c s) (c t)) T *
      expect J d (tilted c l ∅) := by
  have hstep {s : ι} {T : Finset ι} (hs : s ∉ T) : expect J d (tilted c l (insert s T)) =
      gram G (c s) l * expect J d (tilted c l T) +
        ∑ t ∈ T, gram G (c s) (c t) * expect J d (tilted c l (T.erase t)) := by
    have e1 : tilted c l (insert s T) = fun ξ => linear (c s) ξ * tilted c l T ξ := by
      funext ξ
      rw [tilted, prod_insert hs, tilted, mul_assoc]
    have ht (i : W) (t : ι) : Tame (fun _ => 0) fun ξ => c t i * tilted c l (T.erase t) ξ :=
      (tame_tilted c l _).const_mul _
    have ht' (i : W) : Tame (fun _ => 0) fun ξ => l i * tilted c l T ξ :=
      (tame_tilted c l _).const_mul _
    rw [e1, expect_linear_mul hJ hJ0 hd hG (tame_tilted c l T)
      (fun i => (Tame.sum (fun _ => le_rfl) _ fun t _ => ht i t).add (ht' i))
      (hasDerivAt_tilted c l T) (c s)]
    have e2 (z : W) : expect J d (fun ξ => ∑ t ∈ T, c t z * tilted c l (T.erase t) ξ +
        l z * tilted c l T ξ) = ∑ t ∈ T, c t z * expect J d (tilted c l (T.erase t)) +
          l z * expect J d (tilted c l T) := by
      rw [expect_add hJ hJ0 hd (Tame.sum (fun _ => le_rfl) _ fun t _ => ht z t) (ht' z),
        expect_sum hJ hJ0 hd _ fun t _ => ht z t]
      simp only [expect_const_mul]
    simp only [e2, mul_add, sum_add_distrib]
    rw [add_comm]
    congr 1
    · rw [gram, sum_mul]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun z _ => by ring
    · simp only [mul_sum]
      rw [sum_congr rfl fun y _ => sum_comm, sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [gram, sum_mul]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun z _ => by ring
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    subst hn
    rcases T.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
    · rw [matching_empty, one_mul]
    · have hc := card_erase_lt_of_mem hs
      have h1 := hstep (notMem_erase s T)
      rw [insert_erase hs, ih _ hc _ rfl] at h1
      rw [h1, matching_eq hC hs, add_mul, mul_assoc, sum_mul]
      congr 1
      refine sum_congr rfl fun t _ => ?_
      rw [ih _ (card_erase_le.trans_lt hc) _ rfl, mul_assoc]

end Scalar

section Vector

variable {V : Type*} [Fintype V] [DecidableEq V] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The same matrix in every coordinate. -/
def tensor (κ : Type*) [DecidableEq κ] (J : V → V → ℝ) (p q : V × κ) : ℝ :=
  if p.2 = q.2 then J p.1 q.1 else 0

omit [DecidableEq V] in
theorem sum_tensor (J : V → V → ℝ) (p : V × κ) (f : V × κ → ℝ) :
    ∑ q, tensor κ J p q * f q = ∑ y, J p.1 y * f (y, p.2) := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun y _ => by simp [tensor]

omit [DecidableEq V] in
theorem rate_tensor (J : V → V → ℝ) (p : V × κ) : rate (tensor κ J) p = rate J p.1 := by
  have := sum_tensor J p fun _ => 1
  simpa [rate] using this

omit [DecidableEq V] in
/-- The Green function of the repeated coupling. -/
theorem green_tensor {J G : V → V → ℝ} {d : V → ℝ}
    (hG : ∀ u w : V → ℝ, (∀ x, d x * u x - ∑ y, J x y * u y = w x) → ∀ x, u x = ∑ y, G x y * w y)
    (u w : V × κ → ℝ) (h : ∀ p, d p.1 * u p - ∑ q, tensor κ J p q * u q = w p) (p : V × κ) :
    u p = ∑ q, tensor κ G p q * w q := by
  rw [sum_tensor]
  exact hG (fun x => u (x, p.2)) (fun x => w (x, p.2)) (fun x => by
    have := h (x, p.2)
    rwa [sum_tensor] at this) p.1

/-- The linear form of the vector `z` at one site. -/
def place (x : V) (z : κ → ℝ) (p : V × κ) : ℝ := if p.1 = x then z p.2 else 0

omit [DecidableEq κ] in
theorem linear_place (x : V) (z : κ → ℝ) (ξ : V × κ → ℝ) :
    linear (place x z) ξ = ∑ k, z k * ξ (x, k) := by
  rw [linear, Fintype.sum_prod_type, sum_eq_single x (fun y _ hy => by simp [place, hy]) (by simp)]
  simp [place]

theorem gram_place (G : V → V → ℝ) (x : V) (z : κ → ℝ) (l : V × κ → ℝ) :
    gram (tensor κ G) (place x z) l = ∑ k, z k * ∑ y, G x y * l (y, k) := by
  have h (p : V × κ) : ∑ q, place x z p * tensor κ G p q * l q =
      place x z p * ∑ y, G p.1 y * l (y, p.2) := by
    simp only [mul_assoc, ← mul_sum]
    rw [sum_tensor]
  rw [gram]
  simp only [h]
  exact linear_place x z fun p => ∑ y, G p.1 y * l (y, p.2)

theorem gram_place_place (G : V → V → ℝ) (x y : V) (z z' : κ → ℝ) :
    gram (tensor κ G) (place x z) (place y z') = G x y * ∑ k, z k * z' k := by
  rw [gram_place, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_eq_single y (fun w _ hw => by simp [place, hw]) (by simp)]
  simp only [place, ite_true]
  ring

end Vector

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict
end
