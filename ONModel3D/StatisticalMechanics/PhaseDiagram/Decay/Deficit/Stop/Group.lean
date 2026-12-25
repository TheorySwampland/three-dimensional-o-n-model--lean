module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Order
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Deduct

/-! The rows of one group of tables of one order: their frozen matrix and their losses lie below
the matrices of the tables without the endpoints, positive/controller.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Endpoint

open Finset Matrix Schatten

variable {V Y X : Type} [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y] {K J : ℕ}

/-- The weight of the rows of a group: the weight of a table and of its endpoint, zero outside the
group. -/
def groupWeight (r : Fin (J+1)) (j : Y → Fin r → V) (h : Y → ℝ) (c : Y → Fin (K+1) → ℝ)
    (a : Cell J K V) : ℝ := ∑ y, if a = ⟨r,(j y,a.2.2)⟩ then c y a.2.2 * h y else 0

omit [Fintype V] [DecidableEq Y] in
theorem groupWeight_eq (r : Fin (J+1)) {j : Y → Fin r → V} (hj : Function.Injective j) (h : Y → ℝ)
    (c : Y → Fin (K+1) → ℝ) (y : Y) (e : Fin (K+1)) :
    groupWeight r j h c (⟨r,(j y,e)⟩ : Cell J K V) = c y e * h y := by
  rw [groupWeight,sum_eq_single_of_mem y (mem_univ y)]
  · simp
  · intro y' _ hy
    have h₁ : j y ≠ j y' := fun k => hy (hj k).symm
    simp [h₁]

omit [Fintype V] [DecidableEq Y] in
theorem groupWeight_ne {r : Fin (J+1)} {j : Y → Fin r → V} {h : Y → ℝ} {c : Y → Fin (K+1) → ℝ}
    {a : Cell J K V} (ha : groupWeight r j h c a ≠ 0) : ∃ y e, a = ⟨r,(j y,e)⟩ := by
  obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero ha
  exact ⟨y,_,(ite_ne_right_iff.mp hy).1⟩

/-- The matrix of the tables of a group. -/
def groupMatrix (h : Y → ℝ) (t : Y → X) (D : X → X → ℝ) : Matrix Y Y ℝ :=
  Matrix.of fun y y' => h y * h y' * D (t y) (t y')

omit [Fintype V] in
omit [DecidableEq Y] in
theorem groupMatrix_pos (h : Y → ℝ) (t : Y → X) {D : X → X → ℝ} (hD : Kernel D) :
    (groupMatrix h t D).PosSemidef := by
  classical
  refine posSemidef_iff.mpr ⟨?_,fun z => ?_⟩
  · ext a b
    simp only [groupMatrix,of_apply,conjTranspose_apply,star_trivial]
    rw [hD.1 (t b) (t a)]
    ring
  · refine (hD.2 Y t fun a => h a * z a).trans (le_of_eq ?_)
    simp only [dotProduct,mulVec,groupMatrix,of_apply,mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

omit [Fintype V] in
theorem group_lift (r : Fin (J+1)) {j : Y → Fin r → V} (hj : Function.Injective j) (h : Y → ℝ)
    (c : Y → Fin (K+1) → ℝ) {p : Cell J K V → X} {t : Y → X} (hp : ∀ y e, p ⟨r,(j y,e)⟩ = t y)
    (D : X → X → ℝ) {e : Cell J K V → ℕ} {k : ℕ} (he : ∀ a, groupWeight r j h c a ≠ 0 → k < e a) :
    lift e (groupWeight r j h c) p k D = (lay r j c)ᵀ * groupMatrix h t D * lay r j c := by
  refine lay_eq r hj _ (fun y y' f f' => ?_) fun a b hab => ?_
  · simp only [lift,of_apply,groupMatrix,groupWeight_eq r hj,hp]
    split_ifs with h₁
    · ring
    · have h₂ (y : Y) (f : Fin (K+1)) (h₃ : ¬ k < e ⟨r,(j y,f)⟩) : c y f * h y = 0 := by
        rw [← groupWeight_eq (J := J) r hj h c]
        exact by_contra fun h₄ => h₃ (he _ h₄)
      by_cases h₃ : k < e ⟨r,(j y,f)⟩
      · have h₄ := h₂ y' f' fun h₄ => h₁ ⟨h₃,h₄⟩
        linear_combination (-(c y f * h y * D (t y) (t y'))) * h₄
      · linear_combination (-(c y' f' * h y' * D (t y) (t y'))) * h₂ y f h₃
  · simp only [lift,of_apply] at hab
    have h₁ := left_ne_zero_of_mul (ite_ne_right_iff.mp hab).2
    exact ⟨groupWeight_ne (left_ne_zero_of_mul h₁),groupWeight_ne (right_ne_zero_of_mul h₁)⟩

omit [Fintype V] in
theorem group_frozen (r : Fin (J+1)) {j : Y → Fin r → V} (hj : Function.Injective j) (h : Y → ℝ)
    (c : Y → Fin (K+1) → ℝ) {p : Cell J K V → X} {t : Y → X} (hp : ∀ y e, p ⟨r,(j y,e)⟩ = t y)
    (G : ℕ → X → X → ℝ) {e : Cell J K V → ℕ} {k : ℕ} (he : ∀ a, groupWeight r j h c a ≠ 0 → k ≤ e a) :
    frozen e (groupWeight r j h c) p G k = (lay r j c)ᵀ * groupMatrix h t (G k) * lay r j c := by
  refine lay_eq r hj _ (fun y y' f f' => ?_) fun a b hab => ?_
  · simp only [frozen,of_apply,groupMatrix,groupWeight_eq r hj,hp]
    have h₂ (y : Y) (f : Fin (K+1)) (h₃ : ¬ k ≤ e ⟨r,(j y,f)⟩) : c y f * h y = 0 := by
      rw [← groupWeight_eq (J := J) r hj h c]
      exact by_contra fun h₄ => h₃ (he _ h₄)
    by_cases h₃ : k ≤ e ⟨r,(j y,f)⟩
    · by_cases h₄ : k ≤ e ⟨r,(j y',f')⟩
      · rw [min_eq_left (le_min h₃ h₄)]
        ring
      · have h₅ := h₂ y' f' h₄
        linear_combination (c y f * h y * (G (min k (min (e ⟨r,(j y,f)⟩) (e ⟨r,(j y',f')⟩))) (t y) (t y') -
          G k (t y) (t y'))) * h₅
    · have h₅ := h₂ y f h₃
      linear_combination (c y' f' * h y' * (G (min k (min (e ⟨r,(j y,f)⟩) (e ⟨r,(j y',f')⟩))) (t y) (t y') -
          G k (t y) (t y'))) * h₅
  · simp only [frozen,of_apply] at hab
    have h₁ := left_ne_zero_of_mul hab
    exact ⟨groupWeight_ne (left_ne_zero_of_mul h₁),groupWeight_ne (right_ne_zero_of_mul h₁)⟩

omit [Fintype V] in
/-- The current rows of a group lie below the spread of any bound of the tables. -/
theorem group_below (r : Fin (J+1)) {j : Y → Fin r → V} (hj : Function.Injective j) (h : Y → ℝ)
    (c : Y → Fin (K+1) → ℝ) {p : Cell J K V → X} {t : Y → X} (hp : ∀ y e, p ⟨r,(j y,e)⟩ = t y)
    (G : ℕ → X → X → ℝ) {e : Cell J K V → ℕ} {k : ℕ} (he : ∀ a, groupWeight r j h c a ≠ 0 → k ≤ e a)
    {M : Matrix Y Y ℝ} (hM : Below (groupMatrix h t (G k)) M) :
    Below (frozen e (groupWeight r j h c) p G k) ((lay r j c)ᵀ * M * lay r j c) := by
  rw [group_frozen r hj h c hp G he,Below,← Matrix.sub_mul,← Matrix.mul_sub]
  exact hM.conjTranspose_mul_mul_same (lay r j c)

/-- The losses of the rows of a group on a set of steps. -/
theorem group_loss {p' : ℝ} (hp' : 1 < p') (r : Fin (J+1)) {j : Y → Fin r → V}
    (hj : Function.Injective j) (h : Y → ℝ) {c : Y → Fin (K+1) → ℝ} (hc : ∀ y, ∑ e, c y e ^ 2 ≤ 1)
    {p : Cell J K V → X} {t : Y → X} (hp : ∀ y e, p ⟨r,(j y,e)⟩ = t y) (Λ : ℕ → X → X → ℝ)
    {e : Cell J K V → ℕ} (I : Finset ℕ) (he : ∀ k ∈ I, ∀ a, groupWeight r j h c a ≠ 0 → k < e a) :
    norm p' (∑ k ∈ I, lift e (groupWeight r j h c) p k (Λ k)) ≤
      norm p' (∑ k ∈ I, groupMatrix h t (Λ k)) := by
  have h₁ : ∑ k ∈ I, lift e (groupWeight r j h c) p k (Λ k) =
      (lay r j c)ᵀ * (∑ k ∈ I, groupMatrix h t (Λ k)) * lay r j c := by
    rw [Matrix.mul_sum,Matrix.sum_mul]
    exact sum_congr rfl fun k hk => group_lift r hj h c hp (Λ k) (he k hk)
  rw [h₁]
  exact norm_sandwich_le hp' (top_lay_le r hj hc) _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Endpoint
end
