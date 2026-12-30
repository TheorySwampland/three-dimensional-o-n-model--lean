module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Pack.Factor
import Mathlib.Tactic.Ring

/-! Equivalence of experiments by private randomization in both
directions. The two draws produce the same joint table. This allows
the redundant part of a report to depend on the tile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open UniqueCFT.Report (Law)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

def Matching (p : Ω → Law A) (q : Ω → Law B) : Prop :=
  ∃ (t : A → B → ℝ) (u : B → A → ℝ),
    (∀ a b, 0 ≤ t a b) ∧ (∀ b a, 0 ≤ u b a) ∧
    (∀ a, ∑ b, t a b = 1) ∧ (∀ b, ∑ a, u b a = 1) ∧
    ∀ σ a b, (p σ).mass a * t a b = (q σ).mass b * u b a

namespace Matching

variable {p : Ω → Law A} {q : Ω → Law B} {r : Ω → Law C} {s : Ω → Law D}

theorem of_equiv (e : A ≃ B) (h : ∀ σ a, (p σ).mass a = (q σ).mass (e a)) :
    Matching p q := by
  refine ⟨fun a b => if e a = b then 1 else 0,fun b a => if a = e.symm b then 1 else 0,
    fun a b => ?_,fun b a => ?_,fun a => by simp,fun b => by simp,fun σ a b => ?_⟩
  · dsimp only
    split <;> norm_num
  · dsimp only
    split <;> norm_num
  · by_cases he : e a = b
    · subst b
      simp [h]
    · simp [he,mt e.eq_symm_apply.mp he]

theorem refl (p : Ω → Law A) : Matching p p := of_equiv (Equiv.refl A) fun _ _ => rfl

theorem symm (h : Matching p q) : Matching q p := by
  obtain ⟨t,u,ht,hu,hs,hr,h⟩ := h
  exact ⟨u,t,hu,ht,hr,hs,fun σ b a => (h σ a b).symm⟩

theorem trans (h₁ : Matching p q) (h₂ : Matching q r) : Matching p r := by
  obtain ⟨t,u,ht,hu,hs,hr,h⟩ := h₁
  obtain ⟨v,w,hv,hw,hi,hj,h'⟩ := h₂
  refine ⟨fun a c => ∑ b, t a b * v b c,fun c a => ∑ b, w c b * u b a,
    fun a c => Finset.sum_nonneg fun b _ => mul_nonneg (ht a b) (hv b c),
    fun c a => Finset.sum_nonneg fun b _ => mul_nonneg (hw c b) (hu b a),
    fun a => ?_,fun c => ?_,fun σ a c => ?_⟩
  · rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,hi,mul_one,hs]
  · rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,hr,mul_one,hj]
  · rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_assoc,h,← mul_assoc _ (w c b),← h']
    ring

theorem pair (h₁ : Matching p q) (h₂ : Matching r s) :
    Matching (fun σ => (p σ).pair (r σ)) (fun σ => (q σ).pair (s σ)) := by
  obtain ⟨t,u,ht,hu,hs,hr,h⟩ := h₁
  obtain ⟨v,w,hv,hw,hi,hj,h'⟩ := h₂
  refine ⟨fun a b => t a.1 b.1 * v a.2 b.2,fun b a => u b.1 a.1 * w b.2 a.2,
    fun _ _ => mul_nonneg (ht _ _) (hv _ _),fun _ _ => mul_nonneg (hu _ _) (hw _ _),
    fun a => ?_,fun b => ?_,fun σ a b => ?_⟩
  · rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum,hi,mul_one,hs]
  · rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum,hj,mul_one,hr]
  · simp only [Law.pair]
    rw [mul_mul_mul_comm,h,h',mul_mul_mul_comm]

theorem private_draw (p : Ω → Law A) (k : A → Law B) {q : Ω → Law (A × B)}
    (h : ∀ σ a, (q σ).mass a = (p σ).mass a.1 * (k a.1).mass a.2) :
    Matching p q := by
  refine ⟨fun a b => if a = b.1 then (k a).mass b.2 else 0,
    fun b a => if a = b.1 then 1 else 0,fun a b => ?_,fun b a => ?_,fun a => ?_,
    fun b => by simp,fun σ a b => ?_⟩
  · dsimp only
    split
    · exact ((k _).positive _).le
    · exact le_rfl
  · dsimp only
    split <;> norm_num
  · rw [Fintype.sum_prod_type,Finset.sum_comm]
    simpa using (k a).total
  · by_cases he : a = b.1
    · simp [he,h]
    · simp [he]

theorem noise (p : Ω → Law A) (b : Law B) : Matching p (fun σ => (p σ).pair b) :=
  private_draw p (fun _ => b) fun _ _ => rfl

theorem constant (a : Law A) (b : Law B) : Matching (fun _ => a) (fun _ => b) :=
  ⟨fun _ y => b.mass y,fun _ x => a.mass x,fun _ _ => (b.positive _).le,
    fun _ _ => (a.positive _).le,fun _ => b.total,fun _ => a.total,fun _ _ _ => mul_comm _ _⟩

theorem product_total {I : Type} [Fintype I] [DecidableEq I] (t : I → A → ℝ)
    (h : ∀ i, ∑ a, t i a = 1) : (∑ x : I → A, ∏ i, t i (x i)) = 1 := by
  classical
  have hp := Finset.prod_univ_sum (fun _ : I => (Finset.univ : Finset A)) t
  rw [Fintype.piFinset_univ] at hp
  exact hp.symm.trans (Finset.prod_eq_one fun i _ => h i)

theorem array {I : Type} [Fintype I] [DecidableEq I] {P : I → Ω → Law A} {Q : I → Ω → Law B}
    (h : ∀ i, Matching (P i) (Q i)) :
    Matching (fun σ => Law.array fun i => P i σ) (fun σ => Law.array fun i => Q i σ) := by
  unfold Matching at h
  choose t u ht hu hs hr he using h
  refine ⟨fun x y => ∏ i, t i (x i) (y i),fun y x => ∏ i, u i (y i) (x i),
    fun x y => Finset.prod_nonneg fun i _ => ht i _ _,
    fun y x => Finset.prod_nonneg fun i _ => hu i _ _,
    fun x => product_total _ (fun i => hs i (x i)),
    fun y => product_total _ (fun i => hr i (y i)),fun σ x y => ?_⟩
  simp only [Law.array,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => he i σ _ _

end Matching

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
end
