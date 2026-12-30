module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Experiment
import Mathlib.Tactic.Positivity

/-! True and restricted prefix probabilities. The one-cell
extension property excludes a positive restricted branch with
zero full conditional mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter
open UniqueCFT.Report (Law)
open Trace (mass conditional joint)
open scoped Classical

variable {Ω Y Z : Type} [Fintype Ω] {Q : Law Ω}

theorem mass_pos (Q : Law Ω) (f : Ω → Y) (x : Ω) :
    0 < Trace.mass univ Q.mass f (f x) :=
  Trace.mass_positive (fun w _ => Q.positive w) (mem_image_of_mem f (mem_univ x))

theorem mass_congr (Q : Law Ω) {f : Ω → Y} {g : Ω → Z} {y : Y} {z : Z}
    (h : ∀ w, f w = y ↔ g w = z) :
    Trace.mass univ Q.mass f y = Trace.mass univ Q.mass g z := by
  unfold Trace.mass
  simp only [h]

theorem mass_none {f : Ω → Y} {y : Y} (h : ¬∃ x, f x = y) :
    Trace.mass univ Q.mass f y = 0 := by
  unfold Trace.mass
  rw [show univ.filter (fun x => f x = y) = ∅ from filter_eq_empty_iff.mpr
    (fun x _ he => h ⟨x,he⟩),sum_empty]

namespace Experiment

variable {B A I : Type} {n : ℕ} (P : Experiment Ω B A I n) (Q : Law Ω)

def localRate (j : Fin n) (x : Ω) (b : A) :=
  conditional univ Q.mass (P.short j) (P.mark j) (P.short j x) b

def rate (j : Fin n) (x : Ω) (b : A) :=
  conditional univ Q.mass (P.full j) (P.mark j) (P.full j x) b

def ratio (j : Fin n) (x : Ω) :=
  P.localRate Q j x (P.mark j x) / P.rate Q j x (P.mark j x)

theorem local_nonneg (j : Fin n) (x : Ω) (b : A) : 0 ≤ P.localRate Q j x b :=
  div_nonneg (sum_nonneg fun z _ => (Q.positive z).le) (mass_pos Q _ _).le

theorem local_pos (j : Fin n) (x : Ω) : 0 < P.localRate Q j x (P.mark j x) :=
  div_pos (mass_pos Q (joint (P.short j) (P.mark j)) x) (mass_pos Q _ _)

theorem rate_pos (j : Fin n) (x : Ω) : 0 < P.rate Q j x (P.mark j x) :=
  div_pos (mass_pos Q (joint (P.full j) (P.mark j)) x) (mass_pos Q _ _)

theorem ratio_pos (j : Fin n) (x : Ω) : 0 < P.ratio Q j x :=
  div_pos (P.local_pos Q j x) (P.rate_pos Q j x)

theorem local_total [Fintype A] (j : Fin n) (x : Ω) :
    ∑ b, P.localRate Q j x b = 1 :=
  Trace.conditional_total (fun z _ => Q.positive z) (mem_image_of_mem _ (mem_univ x)) _

variable {P Q} {j : Fin n} {x z : Ω} {b : A}

theorem Regular.branch (h : P.Regular) (hb : P.localRate Q j x b ≠ 0) :
    ∃ w, P.full j w = P.full j x ∧ P.mark j w = b := by
  have he : ∃ w, joint (P.short j) (P.mark j) w = (P.short j x,b) := by
    by_contra hne
    exact hb (by rw [localRate,conditional,mass_none hne,zero_div])
  obtain ⟨w,hw⟩ := he
  obtain ⟨u,hu,hu'⟩ := h.attain j x w (congrArg Prod.fst hw).symm
  exact ⟨u,h.full_eq.mpr hu,hu'.trans (congrArg Prod.snd hw)⟩

theorem Regular.cancel (h : P.Regular) (Q : Law Ω) (j : Fin n) (x : Ω) (b : A) :
    P.rate Q j x b * (P.localRate Q j x b / P.rate Q j x b) = P.localRate Q j x b := by
  by_cases h₀ : P.localRate Q j x b = 0
  · simp [h₀]
  obtain ⟨w,hw,he⟩ := h.branch h₀
  have ht := P.rate_pos Q j w
  rw [rate,hw,he] at ht
  exact mul_div_cancel₀ _ ht.ne'

theorem Regular.known_ratio (h : P.Regular) (Q : Law Ω) (j : Fin n) :
    P.Known (j.val+1) (P.ratio Q j) := by
  intro x z h'
  obtain ⟨hx,he⟩ := P.key_succ.mp h'
  rw [ratio,ratio,localRate,localRate,rate,rate,he,h.restrict _ _ _ hx,h.full_eq.mpr hx]

end Experiment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
