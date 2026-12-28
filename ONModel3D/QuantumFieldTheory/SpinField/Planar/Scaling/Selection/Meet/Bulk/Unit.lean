module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk.Proxy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Strict
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The lower bound in units of the number of interior sites.
For a single finite insertion every nonzero local change gives
strict positivity, uniformly in the number of translates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk

open Reference Reading Fisher Erase MeasureTheory Finset
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A]
    {U W S T V : Finset Site} {J : Finset (↥V)}
    (a d : A) (f : (↥U → A) → ℝ) (g : (↥W → A) → ℝ)
    (hf : Covers U S V) (hg : Covers W T V) {q : Letters A}

theorem positive (hq : ∀ B x, 0 < entries q B x)
    {x : Site → A} (hx : root a d f x ≠ 0) : 0 < density a d f q := by
  unfold density
  apply sum_pos' (fun y _ => mul_nonneg (hq _ y).le (sq_nonneg _))
  exact ⟨(offsets U).restrict x,mem_univ _,mul_pos (hq _ _)
    (sq_pos_of_ne_zero (by rwa [root_restrict]))⟩

theorem nonneg (q : Letters A) : 0 ≤ density a d f q :=
  sum_nonneg fun _ _ => mul_nonneg measureReal_nonneg (sq_nonneg _)

omit [Fintype A] in
theorem same (q : Letters A) : error a d f f q = 0 := by simp [error]

variable [MeasurableSingletonClass A] [Nonempty A] {b : ℕ} {K : Channel b A} {κ : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Reading.Tests A E} (Q : Sample B q) (hk : K.push q = q)

def unit (J : Finset (↥V)) :=
  let u := B.expand V (table g hg)
  Fisher.response Q hk u u / J.card

include hf in
theorem compare (hp : Private K) (hκ : 0 < κ) (hu : κ ≤ 1) (hl : Floor K κ)
    (hq : Homogeneous q) (hs : Inside U S J) (ht : Inside W T J) (hj : J.Nonempty) :
    κ^2 / (1+κ^2) * density a d g q - error a d f g q ≤
      2 * (offsets (U ∪ K.cell)).card * unit g hg Q hk J := by
  have h := proxy a d f g hf hg Q hk hp hκ hu hl hq hs ht
  have hJ : 0 < (J.card : ℝ) := by exact_mod_cast card_pos.mpr hj
  dsimp only [unit]
  rw [response_diag,← mul_div_assoc,le_div_iff₀ hJ]
  exact le_trans (le_of_eq (by ring)) h

theorem uniform (hp : Private K) (hκ : 0 < κ) (hu : κ ≤ 1) (hl : Floor K κ)
    (hq : Homogeneous q) (ht : Inside W T J) (hj : J.Nonempty) :
    κ^2 / (1+κ^2) * density a d g q ≤
      2 * (offsets (W ∪ K.cell)).card * unit g hg Q hk J := by
  simpa only [same,sub_zero] using compare a d g g hg hg Q hk hp hκ hu hl hq ht ht hj

theorem strict (hp : Private K) (hq : Homogeneous q)
    {x : Site → A} (hx : root a d g x ≠ 0) (ht : Inside W T J) (hj : J.Nonempty) :
    0 < unit g hg Q hk J := by
  obtain ⟨κ,hκ,hu,hl⟩ := floor K
  have hd := positive a d g Q.positive hx
  have hb := uniform a d g hg Q hk hp hκ hu.le hl hq ht hj
  exact pos_of_mul_pos_right ((by positivity : 0 < κ^2 / (1+κ^2) * density a d g q).trans_le hb)
    (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk
