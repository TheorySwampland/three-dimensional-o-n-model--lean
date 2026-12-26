module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Window
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Climb
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Shelf

/-! The low-order condition of a screen follows from the dyadic marks on the slots ahead of
the face. The face itself is included until the last report on it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open MeasureTheory Finset Report Ladder
open Schatten (norm)
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {e : ℕ}

/-- Restricting every slot to a single set is a restriction of the rows and of the columns. -/
theorem norm_window (a : Fin e) {U F : (Fin e → V) → ℝ} {B : Set V}
    (h : ∀ x, (∀ i, x i ∈ B) → U x = F x) :
    norm 4 (unfold a fun x => if ∀ i, x i ∈ B then U x else 0) ≤
      norm 4 (Schatten.rows (· ∈ B) (unfold a F)) := by
  let l (y : {i // i ≠ a} → V) := decide (∀ i, y i ∈ B)
  refine le_trans (le_of_eq ?_) (Schatten.norm_columnPart_le l true
    (Schatten.rows (· ∈ B) (unfold a F)))
  congr 1
  ext v y
  let x : Fin e → V := fun i => if h : i = a then v else y ⟨i,h⟩
  have he : (∀ i, x i ∈ B) ↔ v ∈ B ∧ ∀ i, y i ∈ B := by
    refine ⟨fun h₁ => ⟨by simpa [x] using h₁ a,fun i => ?_⟩,fun ⟨hv,hy⟩ i => ?_⟩
    · simpa [x,i.property] using h₁ i.val
    · unfold x
      split_ifs <;> first | exact hv | exact hy _
  rw [Schatten.columnPart_apply]
  change (if ∀ i, x i ∈ B then U x else 0) = if l y = true then (if v ∈ B then F x else 0) else 0
  by_cases hx : ∀ i, x i ∈ B
  · simp [l,(he.mp hx).1,(he.mp hx).2,hx,h x hx]
  · rw [ite_eq_right hx]
    by_cases hv : v ∈ B
    · have hy : ¬∀ i, y i ∈ B := fun hy => hx (he.mpr ⟨hv,hy⟩)
      exact (ite_eq_right (show l y ≠ true from fun h' => hy (of_decide_eq_true h'))).symm
    · simp [hv]

omit [Fintype V] [DecidableEq V] in
theorem rows_restrict (a : Fin e) (B : Set V) (F : (Fin e → V) → ℝ) :
    Schatten.rows (· ∈ B) (unfold a F) = unfold a (Tensor.restrict a B F) := by
  ext v y
  simp [Schatten.rows,unfold,Tensor.slot,Tensor.restrict]

theorem norm_window_two (a : Fin e) {U F : (Fin e → V) → ℝ} {B D E : Set V}
    (h : ∀ x, (∀ i, x i ∈ B) → U x = F x) (hc : B ⊆ D ∪ E) :
    norm 4 (unfold a fun x => if ∀ i, x i ∈ B then U x else 0) ≤
      norm 4 (unfold a (Tensor.restrict a D F)) + norm 4 (unfold a (Tensor.restrict a E F)) := by
  rw [← rows_restrict,← rows_restrict]
  refine (norm_window a h).trans ?_
  let Q : Bool → V → Prop := fun b x => if b then x ∈ D else x ∈ E
  have h₁ : norm 4 (Schatten.rows (· ∈ B) (unfold a F)) ≤
      ∑ b, norm 4 (Schatten.rows (Q b) (unfold a F)) := by
    refine Schatten.norm_rows_cover fun x hx => .inl ?_
    rcases hc hx with hD | hE
    exacts [⟨true,hD⟩,⟨false,hE⟩]
  simpa [Q,Fintype.sum_bool] using h₁

variable {N : ℕ+} {s w : ℝ} {R K : ℕ} {P : Protocol ↥(slab s w R) K}
  {E : (SpinConfiguration N → ℝ) → ℝ} {Q : ↥(slab s w R) → SpinConfiguration N → ℝ}

/-- All positions on and in front of the last face read. -/
def Ahead (P : Protocol ↥(slab s w R) K) (k : ℕ) (x : ↥(slab s w R)) : Prop :=
  ∀ i : Fin K, i.val < k → (P.site i).val 0 ≤ x.val 0

/-- A test of the current low orders, on dyadic cells only. -/
def Current (P : Protocol ↥(slab s w R) K) (k : ℕ)
    (E : (SpinConfiguration N → ℝ) → ℝ) (Q : ↥(slab s w R) → SpinConfiguration N → ℝ)
    (δ : ℝ) : Prop :=
  ∀ e : ℕ, e = 2 ∨ e = 3 → ∀ (a : Fin e) (I : Tag R),
    norm 4 (unfold a (Tensor.restrict a (I.region s w)
      fun x => if ∀ i, Ahead P k (x i) then Tensor.joint E Q x else 0)) ≤ I.width ^ δ

theorem Current.low {k : ℕ} {δ A : ℝ} {p : ℤ} {r : ℕ} (hc : Current P k E Q δ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hA : 4 + 402/δ ≤ A) (hR : 0 < R) (hr : 10 ≤ r)
    (hr' : (2:ℝ)^(A+1) ≤ r) (hrJ : r ≤ lastOrder A R)
    (hp : ∀ i : Fin K, i.val < k → (P.site i).val 0 ≤ p) : LowSmall E Q p R r A := by
  intro e he t ht a
  let u := 10 * (r:ℝ)^(2-A)
  have hA' : 4 ≤ A := by linarith [show 0 < 402/δ by positivity]
  have hu : 1/(R:ℝ) ≤ u := width_ge hA' hr' hR hrJ
  obtain ⟨hu',huδ⟩ := width_le hδ hA hr
  obtain ⟨I,J,hI,hJ,hB⟩ := Tag.cover hR s w t hu hu'
  let F (x : Fin e → ↥(slab s w R)) := if ∀ i, Ahead P k (x i) then Tensor.joint E Q x else 0
  have heq (x : Fin e → ↥(slab s w R)) (hx : ∀ i, x i ∈ band _ t u R) : Tensor.joint E Q x = F x := by
    refine (ite_eq_left (fun b i hi => (hp i hi).trans ?_)).symm
    have h₀ := (hx b).1
    omega
  refine (norm_window_two a heq hB).trans ((add_le_add (hc e he a I) (hc e he a J)).trans ?_)
  have hu₀ : 0 ≤ u := le_trans (by positivity) hu
  have h₁ (D : Tag R) (hd : D.width ≤ 4 * u) : D.width ^ δ ≤ 4 * (r:ℝ) ^ (-201:ℝ) := by
    refine (Real.rpow_le_rpow D.width_pos.le hd hδ.le).trans ?_
    rw [Real.mul_rpow (by norm_num) hu₀]
    exact mul_le_mul ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) hδ').trans_eq
      (Real.rpow_one _)) huδ (Real.rpow_nonneg hu₀ _) (by norm_num)
  refine (add_le_add (h₁ I hI) (h₁ J hJ)).trans ?_
  have hr₁ : (10:ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ : (0:ℝ) < r := by linarith
  have h₂ : (r:ℝ) * (r:ℝ)^(-201:ℝ) = (r:ℝ)^(-200:ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one (r:ℝ)]
    rw [← Real.rpow_add hr₀]
    norm_num
  rw [← h₂]
  nlinarith [show 0 < (r:ℝ)^(-201:ℝ) by positivity]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
