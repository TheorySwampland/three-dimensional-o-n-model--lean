module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Cost.Input

/-! Composition of paired drift prices with a fixed schedule. The norm and time
estimates always use the very same two-mark bound. See positive/insert.md (8), (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick Old)
open scoped Classical

open MeasureTheory
open Ladder.Pair (Form value Natural)
open Ladder.Lift (price block sheet)
open LowSplit (power rate fractionPower)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m J ℓ R d n n' : ℕ}
  {T : Walk μ K} {S : Low.Stop T} {s w : ℝ}
  {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
  {Λ : Scale ↥(slab s w R)} {p δ B C A E a b c c' D D' : ℝ}
  {v : Fin K → Record K → Ω → ℝ} {g : Fin K → Record K → ℝ}
  {I I' : Mark R} {P : LowSplit S Q site m Λ p δ B a}

/-- The cost of a drift with n pieces. D is the constant in the time interpolation and c
is the cost before this interpolation. -/
def Charged (P : LowSplit S Q site m Λ p δ B a) (J : ℕ) (I I' : Mark R) (n : ℕ)
    (D c : ℝ) (F : PairStream ↥(slab s w R) K) : Prop :=
  ∃ f, Two S.chance.tree p δ B c I I' f ∧
    Cut.Paid S.chance.tree K P.clock fractionPower D rate S.time n
      (fun j ξ => block site m J Λ (I.label s w) (I'.label s w) j (F j ξ)) f

namespace Charged

variable {F G : PairStream ↥(slab s w R) K} (h : Charged P J I I' n D c F)

include h

theorem mono (hB : 0 ≤ B) (hc : c ≤ c') : Charged P J I I' n D c' F := by
  obtain ⟨f,hf,hF⟩ := h
  exact ⟨f,hf.mono hB hc,hF⟩

theorem weaken (hD : D ≤ D') : Charged P J I I' n D' c F := by
  obtain ⟨f,hf,hF⟩ := h
  exact ⟨f,hf,hF.weaken hD⟩

theorem congr (he : ∀ j : Fin K, ∀ ξ, j.val < S.time ξ → ∀ x y, G j ξ x y = F j ξ x y) :
    Charged P J I I' n D c G := by
  obtain ⟨f,hf,hF⟩ := h
  refine ⟨f,hf,hF.congr (fun j ξ hj => ?_) fun _ => le_rfl⟩
  rw [funext fun x => funext (he j ξ hj x)]

theorem add (hp : 2 ≤ p) (h' : Charged P J I I' n' D c' G) :
    Charged P J I I' (n+n') D (c+c') (fun j ξ x y => F j ξ x y + G j ξ x y) := by
  obtain ⟨f,hf,hF⟩ := h
  obtain ⟨g,hg,hG⟩ := h'
  exact ⟨_,hf.add hp hg,(hF.add hG).congr (fun j ξ _ => raise_add _ _ _) fun _ => le_rfl⟩

theorem scale {t : ℝ} (ht : |t| ≤ 1) :
    Charged P J I I' n D c (fun j ξ x y => t * F j ξ x y) := by
  obtain ⟨f,hf,hF⟩ := h
  exact ⟨_,hf,(hF.smul ht).congr (fun j ξ _ => raise_smul _ _ _) fun _ => le_rfl⟩

theorem neg : Charged P J I I' n D c (fun j ξ x y => -F j ξ x y) :=
  (h.scale (by norm_num : |(-1:ℝ)| ≤ 1)).congr fun _ _ _ _ _ => (neg_one_mul _).symm

theorem flip : Charged P J I' I n D c (fun j ξ x y => F j ξ y x) := by
  obtain ⟨f,hf,hF⟩ := h
  refine ⟨_,hf.swap,hF.transpose.congr (fun j ξ _ => ?_) fun _ => le_rfl⟩
  ext x y
  simp only [Lift.block,raise,of_apply,transpose_apply,and_comm,
    mul_comm (labelWeight _ _ _ _ _ _ _ _ x)]

end Charged

/-- A single term for a drift admitting a predictable bound before each active step. -/
theorem charged_variation {F : PairStream ↥(slab s w R) K} {x : Fin K → Record K → ℝ}
    (hx : ∀ j ξ, 0 ≤ x j ξ) (hk : ∀ j : Fin K, Report.Known j.val (x j))
    (hF : ∀ j : Fin K, ∀ ξ, j.val < S.time ξ →
      norm 4 (block site m J Λ (I.label s w) (I'.label s w) j (F j ξ)) ≤ x j ξ)
    {f : Record K → ℝ} (hf : Two S.chance.tree p δ B c I I' f)
    (h : ∀ ξ, ∑ j : Fin K with j.val < S.time ξ, x j ξ ≤ f ξ) :
    Charged P J I I' 1 1 c F := by
  let y (j : ℕ) (ξ : Record K) := if hj : j < K then if j < S.time ξ then x ⟨j,hj⟩ ξ else 0 else 0
  let M (j : ℕ) (ξ : Record K) := if hj : j < K then if j < S.time ξ then
    block site m J Λ (I.label s w) (I'.label s w) ⟨j,hj⟩ (F ⟨j,hj⟩ ξ) else 0 else 0
  have hy (j ξ) : 0 ≤ y j ξ := by
    unfold y
    split_ifs <;> first | exact hx _ _ | exact le_rfl
  have ht (j : ℕ) (hj : j < K) : S.chance.tree.Known j (y j) := by
    intro ξ ξ' h'
    simp only [y,hj,dite_true,S.known j ξ ξ' h',hk ⟨j,hj⟩ ξ ξ' h']
  have hM (j : ℕ) (hj : j < K) (ξ : Record K) : norm 4 (M j ξ) ≤ y j ξ := by
    by_cases hl : j < S.time ξ
    · simp only [M,y,hj,dite_true,hl,ite_true]
      exact hF ⟨j,hj⟩ ξ hl
    · simp [M,y,hj,hl,Schatten.norm_zero (by norm_num : (1:ℝ)<4)]
  let D := Cut.variationTerm P.clock (by norm_num [fractionPower] : 0 ≤ fractionPower)
    (by norm_num [fractionPower]) le_rfl (by norm_num [rate] : rate ≤ 1/2) M hy ht hM
  have hD : D.Whole := fun _ => le_rfl
  refine ⟨_,hf,hD.paid (fun j ξ hj => ?_) fun ξ => ?_⟩
  · change _ = M j.val ξ
    simp [M,hj]
  · change ∑ j ∈ range K, y j ξ ≤ f ξ
    rw [← Fin.sum_univ_eq_sum_range (fun j => y j ξ) K]
    simpa only [sum_filter,y,Fin.isLt,dite_true,Fin.eta] using h ξ

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
