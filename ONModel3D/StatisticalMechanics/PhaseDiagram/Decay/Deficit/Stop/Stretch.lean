module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Far
public import Mathlib.Logic.Equiv.Fin.Basic

/-! The far estimate for the rows of a fixed future, positive/controller.md, the section on the rows
which end at their order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open Finset Matrix

theorem Row.Splits.congr {K : ℕ} {R C : Type} [Fintype R] [Fintype C] [DecidableEq R]
    [DecidableEq C] {G G' : ℕ → Matrix R C ℝ} {P P' : ℕ → Prop} {c : ℝ} (h : Row.Splits K G P c)
    (h' : ∀ j, P' j → P j ∧ G' j = G j) : Row.Splits K G' P' c := by
  obtain ⟨q,T,hT,time,U,V,h₁,h₂,h₃⟩ := h
  exact ⟨q,T,hT,time,U,V,h₁,fun j hj => (h' j hj).2.trans (h₂ j (h' j hj).1),h₃⟩

theorem Row.splits_zero {K : ℕ} {R C : Type} [Fintype R] [Fintype C] [DecidableEq R]
    [DecidableEq C] {G : ℕ → Matrix R C ℝ} {P : ℕ → Prop} (h : ∀ j, P j → G j = 0) : Row.Splits K G P 0 :=
  ⟨0,fun a => a.elim0,fun a => a.elim0,fun a => a.elim0,fun a => a.elim0,fun a => a.elim0,
    fun a => a.elim0,fun j hj => by rw [h j hj]; simp,by simp⟩

namespace Schatten.Span

variable {Ω : Type} [Fintype Ω] {T : Tree Ω} {K : ℕ} {n X : Type} [Fintype n] [DecidableEq n]
  {ζ C₀ c₀ : ℝ} {i₀ : ℕ} (S : Span T K n X ζ C₀ c₀ i₀)

theorem phase_one {j : ℕ} {ω : Ω} (h : S.on j ω) : S.phase j ω = 1 := by rw [phase,ite_eq_left h]

theorem phase_two {j : ℕ} {ω : Ω} (h : ¬ S.on j ω) (h' : ∃ i < j, S.on i ω) : S.phase j ω = 2 := by
  rw [phase,ite_eq_right h,ite_eq_left h']

theorem phase_zero {j : ℕ} {ω : Ω} (h : ¬ S.on j ω) (h' : ¬ ∃ i < j, S.on i ω) : S.phase j ω = 0 := by
  rw [phase,ite_eq_right h,ite_eq_right h']

theorem phase_eq_one {j : ℕ} {ω : Ω} : S.phase j ω = 1 ↔ S.on j ω := by
  refine ⟨fun h => by_contra fun h₁ => ?_,S.phase_one⟩
  by_cases h₂ : ∃ i < j, S.on i ω
  · rw [S.phase_two h₁ h₂] at h
    exact absurd h (by decide)
  · rw [S.phase_zero h₁ h₂] at h
    exact absurd h (by decide)

theorem phase_mono (ω : Ω) {i j : ℕ} (hij : i ≤ j) : S.phase i ω ≤ S.phase j ω := by
  rcases hij.eq_or_lt with rfl | hij'
  · exact le_rfl
  by_cases h : S.on i ω
  · rw [S.phase_one h]
    by_cases h₁ : S.on j ω
    · rw [S.phase_one h₁]
    · rw [S.phase_two h₁ ⟨i,hij',h⟩]
      decide
  · by_cases h₁ : ∃ l < i, S.on l ω
    · obtain ⟨l,hl,hl'⟩ := h₁
      have h₂ : ¬ S.on j ω := fun h₂ => h (S.on_convex ω l i j hl.le hij hl' h₂)
      rw [S.phase_two h ⟨l,hl,hl'⟩,S.phase_two h₂ ⟨l,hl.trans hij',hl'⟩]
    · rw [S.phase_zero h h₁]
      exact Fin.zero_le _

theorem phase_known {j : ℕ} (hj : j ≤ K) : T.Known j (S.phase j) := fun ω ω' h => by
  have h₁ (i : ℕ) (hi : i ≤ j) : S.on i ω = S.on i ω' :=
    S.on_known i (hi.trans hj) ω ω' (T.anti hi h)
  have h₂ : (∃ i < j, S.on i ω) = ∃ i < j, S.on i ω' := propext
    ⟨fun ⟨i,hi,h⟩ => ⟨i,hi,(h₁ i hi.le) ▸ h⟩,fun ⟨i,hi,h⟩ => ⟨i,hi,(h₁ i hi.le).symm ▸ h⟩⟩
  by_cases h₃ : S.on j ω
  · rw [S.phase_one h₃,S.phase_one ((h₁ j le_rfl) ▸ h₃)]
  · by_cases h₄ : ∃ i < j, S.on i ω
    · rw [S.phase_two h₃ h₄,S.phase_two ((h₁ j le_rfl) ▸ h₃) (h₂ ▸ h₄)]
    · rw [S.phase_zero h₃ h₄,S.phase_zero ((h₁ j le_rfl) ▸ h₃) (h₂ ▸ h₄)]

theorem variation_inner {j : ℕ} (hj : j < K) {ω : Ω} (h : S.on j ω) (h' : S.on (j+1) ω) :
    S.variation j ω = raise S.e S.row S.col S.p j (S.F j ω) := by
  have h₁ {s : ℕ} (hs : s ≤ j+1) := cross_eq (e := S.e) (c := S.row) (c' := S.col) (p := S.p) (K := j+1)
    (G := fun k => S.G k ω) (P := fun k x y => S.ε k ω * S.H k ω x y + S.F k ω x y)
    (Λ := fun k => S.Λ k ω) (fun k hk x y => S.step k (by omega) ω x y) hs
  have h₂ := h₁ le_rfl
  have h₃ := h₁ (Nat.le_succ j)
  rw [sum_range_succ,sum_range_succ] at h₂
  have h₄ : raise S.e S.row S.col S.p j (fun x y => S.ε j ω * S.H j ω x y + S.F j ω x y) =
      S.ε j ω • raise S.e S.row S.col S.p j (S.H j ω) + raise S.e S.row S.col S.p j (S.F j ω) := by
    ext a b
    simp only [raise,of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    split_ifs <;> ring
  rw [variation,value,noise,deduction,held_on h,held_on h',held_on h,inner_on h h',h₂,h₃,h₄]
  abel

theorem variation_outer {j : ℕ} {ω : Ω} (h : ¬ S.on j ω) (h' : ¬ S.on (j+1) ω) :
    S.variation j ω = 0 := by
  rw [variation,value,noise,deduction,held_off h,held_off h',held_off h,inner_off fun k => h k.1]
  simp

/-- The label of a step: the state of the stretch and the segment of the drift. -/
def mark {q : ℕ} (f : ℕ → Ω → Fin q) (j : ℕ) (ω : Ω) : Fin (3*q) :=
  finProdFinEquiv (S.phase j ω,f j ω)

theorem mark_segments (t : ℝ) (ht : 0 < t) (i : ℕ) (hi : i₀ ≤ i) : ∃ (q : ℕ) (f : ℕ → Ω → Fin q),
    (q:ℝ) ≤ 3 * C₀ * (2^i)^(1/10000:ℝ) ∧ (∀ j < K, T.Known j (f j)) ∧
    (∀ ω, Row.Fibered fun j => f j ω) ∧ ∀ ω, S.drift ω ^ 2 ≤ t → ∃ c : Fin q → ℝ,
      (∀ b, Row.Splits K (fun j => S.variation j ω)
        (fun j => j < K ∧ f j ω = b ∧ ¬ Row.Stop (fun j => f j ω) j) (c b)) ∧
      ∑ b, c b ^ 2 ≤ (2^i)^(-2*ζ) * t := by
  obtain ⟨q,f,h₁,h₂,h₃,h₄⟩ := S.segments t ht i hi
  have inj {j k : ℕ} {ω : Ω} (h : S.mark f j ω = S.mark f k ω) :
      S.phase j ω = S.phase k ω ∧ f j ω = f k ω := Prod.mk.inj (finProdFinEquiv.injective h)
  refine ⟨3*q,S.mark f,by push_cast; linarith,fun j hj ω ω' h => ?_,fun ω i j k hij hjk h => ?_,
    fun ω hω => ?_⟩
  · rw [mark,mark,S.phase_known hj.le ω ω' h,h₂ j hj ω ω' h]
  · obtain ⟨k₁,k₂⟩ := inj h
    have k₃ : S.phase j ω = S.phase i ω :=
      le_antisymm ((S.phase_mono ω hjk).trans k₁.ge) (S.phase_mono ω hij)
    have k₄ : f j ω = f i ω := h₃ ω i j k hij hjk k₂
    change S.mark f j ω = S.mark f i ω
    rw [mark,mark,k₃,k₄]
  · obtain ⟨c,h₅,h₆⟩ := h₄ ω hω
    refine ⟨fun b => if (finProdFinEquiv.symm b).1 = 1 then c (finProdFinEquiv.symm b).2 else 0,
      fun b => ?_,?_⟩
    · obtain ⟨⟨s,b'⟩,rfl⟩ := finProdFinEquiv.surjective b
      simp only [Equiv.symm_apply_apply]
      have k (j : ℕ) (hj : S.mark f j ω = finProdFinEquiv (s,b') ∧
          ¬ Row.Stop (fun j => S.mark f j ω) j) :
          (S.phase j ω = s ∧ f j ω = b') ∧ S.phase (j+1) ω = s ∧ f (j+1) ω = b' := by
        have k₁ : S.mark f (j+1) ω = S.mark f j ω := not_not.mp hj.2
        exact ⟨Prod.mk.inj (finProdFinEquiv.injective hj.1),
          Prod.mk.inj (finProdFinEquiv.injective (k₁.trans hj.1))⟩
      split_ifs with hs
      · subst hs
        refine (h₅ b').congr fun j hj => ?_
        obtain ⟨⟨k₁,k₂⟩,k₃,k₄⟩ := k j hj.2
        have k₅ := S.phase_eq_one.mp k₁
        have k₆ := S.phase_eq_one.mp k₃
        exact ⟨⟨hj.1,k₅,k₆,k₂,k₄⟩,S.variation_inner hj.1 k₅ k₆⟩
      · refine Row.splits_zero fun j hj => ?_
        obtain ⟨⟨k₁,k₂⟩,k₃,k₄⟩ := k j hj.2
        exact S.variation_outer (fun h => hs (k₁ ▸ S.phase_eq_one.mpr h))
          fun h => hs (k₃ ▸ S.phase_eq_one.mpr h)
    · rw [← finProdFinEquiv.sum_comp]
      simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type]
      refine le_trans (le_of_eq ?_) h₆
      rw [Fin.sum_univ_three]
      simp

end Schatten.Span

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
