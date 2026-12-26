module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Path
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Divide

/-! Finite sums of drift terms with one path cost, common parameters and a fixed number of
components. The same cost is used for the entire trajectory and the divisions. See
positive/insert.md (4), (8), (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut

open Matrix Finset Schatten

variable {Ω : Type} [Fintype Ω] {T : Schatten.Tree Ω} {K : ℕ} {R C : Type} [Fintype R] [Fintype C]
  [DecidableEq R] [DecidableEq C] {G : ℕ → ℕ} {fixed : ∀ M, ℕ → Fin (G M)} {θ c₀ c₁ γ : ℝ}

/-- The local cost at the whole time is at most the full cost. -/
def Term.Whole (S : Term T K R C fixed θ c₀ γ) : Prop := ∀ ω, S.size ω (range K) ≤ S.full ω

theorem Term.Whole.splits {S : Term T K R C fixed θ c₀ γ} (h : S.Whole) (hθ : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hc : 0 ≤ c₀) (ω : Ω) :
    Row.Splits K (fun j => S.drift j ω) (· < K) (c₀ * S.full ω) := by
  have h₁ := S.splits ω (range K) fun _ => mem_range.mp
  have h₂ := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (S.size_nonneg ω _) (h ω) (sub_nonneg.mpr hθ1))
    (Real.rpow_nonneg (S.full_nonneg ω) θ)
  rw [← Real.rpow_add_of_nonneg (S.full_nonneg ω) (sub_nonneg.mpr hθ1) hθ,
    sub_add_cancel,Real.rpow_one] at h₂
  exact (h₁.mono (mul_le_mul_of_nonneg_left h₂ hc)).congr fun _ hj => ⟨mem_range.mpr hj,rfl⟩

/-- A collection of terms with a bound on the sum of the full costs. Only the drift on
the live steps needs to agree. -/
def Paid (T : Schatten.Tree Ω) (K : ℕ) (fixed : ∀ M, ℕ → Fin (G M)) (θ c₀ γ : ℝ)
    (τ : Ω → ℕ) (n : ℕ) (F : Fin K → Ω → Matrix R C ℝ) (a : Ω → ℝ) : Prop :=
  ∃ S : Fin n → Term T K R C fixed θ c₀ γ, (∀ i, (S i).Whole) ∧
    (∀ j : Fin K, ∀ ω, j.val < τ ω → F j ω = ∑ i, (S i).drift j ω) ∧
    ∀ ω, ∑ i, (S i).full ω ≤ a ω

variable {τ : Ω → ℕ} {n m : ℕ} {F F' : Fin K → Ω → Matrix R C ℝ} {a a' : Ω → ℝ}

theorem Term.Whole.paid {S : Term T K R C fixed θ c₀ γ} (h : S.Whole)
    (he : ∀ j : Fin K, ∀ ω, j.val < τ ω → F j ω = S.drift j ω) (ha : ∀ ω, S.full ω ≤ a ω) :
    Paid T K fixed θ c₀ γ τ 1 F a := by
  refine ⟨fun _ => S,fun _ => h,fun j ω hj => ?_,fun ω => ?_⟩
  · simpa only [Fin.sum_univ_one] using he j ω hj
  · simpa only [Fin.sum_univ_one] using ha ω

theorem Paid.nonneg (h : Paid T K fixed θ c₀ γ τ n F a) (ω : Ω) : 0 ≤ a ω := by
  obtain ⟨S,_,_,ha⟩ := h
  exact (sum_nonneg fun i _ => (S i).full_nonneg ω).trans (ha ω)

theorem Paid.congr (h : Paid T K fixed θ c₀ γ τ n F a)
    (he : ∀ j : Fin K, ∀ ω, j.val < τ ω → F' j ω = F j ω) (ha : ∀ ω, a ω ≤ a' ω) :
    Paid T K fixed θ c₀ γ τ n F' a' := by
  obtain ⟨S,hS,hF,h₁⟩ := h
  exact ⟨S,hS,fun j ω hj => (he j ω hj).trans (hF j ω hj),fun ω => (h₁ ω).trans (ha ω)⟩

theorem Paid.add (h : Paid T K fixed θ c₀ γ τ n F a) (h' : Paid T K fixed θ c₀ γ τ m F' a') :
    Paid T K fixed θ c₀ γ τ (n+m) (fun j ω => F j ω + F' j ω) (fun ω => a ω + a' ω) := by
  obtain ⟨S,hS,hF,h₁⟩ := h
  obtain ⟨S',hS',hF',h₁'⟩ := h'
  refine ⟨Fin.append S S',fun i => ?_,fun j ω hj => ?_,fun ω => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [Fin.append_left] using hS i
    · simpa only [Fin.append_right] using hS' i
  · simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,hF j ω hj,hF' j ω hj]
  · simpa only [Fin.sum_univ_add,Fin.append_left,Fin.append_right] using add_le_add (h₁ ω) (h₁' ω)

theorem Paid.sum {ι : Type} [Fintype ι] {F : ι → Fin K → Ω → Matrix R C ℝ} {a : ι → Ω → ℝ}
    (h : ∀ i, Paid T K fixed θ c₀ γ τ n (F i) (a i)) :
    Paid T K fixed θ c₀ γ τ (Fintype.card ι * n) (fun j ω => ∑ i, F i j ω) (fun ω => ∑ i, a i ω) := by
  choose S hS hF h₁ using h
  let e : Fin (Fintype.card ι * n) ≃ ι × Fin n :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin])).symm
  refine ⟨fun i => S (e i).1 (e i).2,fun _ => hS _ _,fun j ω hj => ?_,fun ω => ?_⟩
  · have h₂ := Equiv.sum_comp e fun i => (S i.1 i.2).drift j ω
    rw [Fintype.sum_prod_type] at h₂
    exact (sum_congr rfl fun i _ => hF i j ω hj).trans h₂.symm
  · have h₂ := Equiv.sum_comp e fun i => (S i.1 i.2).full ω
    rw [Fintype.sum_prod_type] at h₂
    exact h₂.trans_le (sum_le_sum fun i _ => h₁ i ω)

theorem Paid.splits (h : Paid T K fixed θ c₀ γ τ n F a) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hc : 0 ≤ c₀)
    (hτ : ∀ ω, τ ω ≤ K) {D : ℕ → Ω → Matrix R C ℝ}
    (he : ∀ j : Fin K, ∀ ω, j.val < τ ω → D j ω = F j ω) (ω : Ω) :
    Row.Splits K (fun j => D j ω) (· < τ ω) (c₀ * a ω) := by
  obtain ⟨S,hS,hF,h₁⟩ := h
  have h₂ := splits_sum fun i => (hS i).splits hθ hθ1 hc ω
  refine (h₂.mono (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (h₁ ω) hc)).congr fun j hj => ?_
  let k : Fin K := ⟨j,lt_of_lt_of_le hj (hτ ω)⟩
  exact ⟨k.isLt,(he k ω hj).trans (hF k ω hj)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut
end
