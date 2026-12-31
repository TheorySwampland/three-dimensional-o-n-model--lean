module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Phase
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Removing one site at a time reads at most one additional position per positive Taylor degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Finset

variable {A : Type}

/-- Restrict a reading to one value of the complete letter at another position. -/
def pin (x : Site) (a : A) (f : Test A) (w : Site → A) : ℝ :=
  if w x = a then f w else 0

theorem pin_reads {x : Site} {V : Finset Site} {f : Test A} (hf : Reads V f) (a : A) :
    Reads (insert x V) (pin x a f) := by
  refine ⟨fun u v h => ?_,fun w => ?_,fun w => ?_⟩
  · have hx : u x = v x := h _ (mem_insert_self ..)
    have he := hf.support (fun i hi => h i (mem_insert_of_mem hi))
    simp only [pin,hx,he]
  · unfold pin
    split
    · exact hf.pos w
    · exact le_rfl
  · unfold pin
    split
    · exact hf.unit w
    · exact zero_le_one

/-- The spare positions are charged against the remaining Taylor degree. -/
def Fits (V : Finset Site) (p r : ℕ) (f : Test A) : Prop :=
  ∃ S ⊆ V, S.card + r ≤ p ∧ Reads S f

theorem Fits.pin {V : Finset Site} {p l r : ℕ} {f : Test A} {x : Site}
    (h : Fits V p r f) (hx : x ∈ V) (hl : l < r) (a : A) :
    Fits V p l (Translation.pin x a f) := by
  obtain ⟨S,hS,hs,hf⟩ := h
  refine ⟨insert x S,insert_subset hx hS,?_,pin_reads hf a⟩
  have := card_insert_le x S
  omega

variable [Fintype A]

/-- Removed coefficients use the original partition function throughout.
The one-site factor is 1 at degree zero. -/
structure Removal (A : Type) [Fintype A] where
  read : Finset Site → Series A
  weight : Site → ℕ → A → ℝ
  restore : ∀ (S : Finset Site) (x : Site), x ∉ S → ∀ (r : ℕ) {V : Finset Site} {f : Test A},
    Reads V f → read S r f = read (insert x S) r f +
      ∑ l ∈ range r, ∑ a : A, weight x (r-l) a * read (insert x S) l (pin x a f)

structure Match (X Y : Removal A) (W : Series A) (V : Finset Site) (p k : ℕ) (B η : ℝ) : Prop where
  price : 1 ≤ B
  error : 0 ≤ η
  base : ∀ r ≤ k, ∀ {f : Test A}, Fits V p r f → |Y.read ∅ r f| ≤ B
  compare : ∀ r ≤ k, ∀ {f : Test A}, Fits V p r f →
    |X.read ∅ r f - Y.read ∅ r f - W r f| ≤ η
  lower : ∀ r < k, ∀ {f : Test A}, Fits V p r f → W r f = 0
  bound : ∀ x ∈ V, ∀ j, 0 < j → j ≤ k → ∀ a, |X.weight x j a| ≤ B ∧ |Y.weight x j a| ≤ B
  close : ∀ x ∈ V, ∀ j, 0 < j → j ≤ k → ∀ a, |X.weight x j a - Y.weight x j a| ≤ η

theorem peel {V : Finset Site} (f : Finset Site → ℝ) {M : ℝ}
    (h : ∀ S ⊆ V, ∀ x ∈ V, x ∉ S → |f S - f (insert x S)| ≤ M)
    {S : Finset Site} (hs : S ⊆ V) : |f S - f ∅| ≤ (S.card:ℝ)*M := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    obtain ⟨hx',hs'⟩ := insert_subset_iff.mp hs
    rw [card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [abs_sub_comm]
    exact (abs_sub_le _ (f S) _).trans (add_le_add (by rw [abs_sub_comm]; exact ih hs')
      (h S hs' x hx' hx))

def gain (V : Finset Site) (k : ℕ) (A : Type) [Fintype A] (B : ℝ) : ℝ :=
  1 + V.card * (k:ℝ) * Fintype.card A * (2*B)

theorem gain_one (V : Finset Site) (k : ℕ) {B : ℝ} (hB : 1 ≤ B) : 1 ≤ gain V k A B := by
  have h : 0 ≤ B := by linarith
  exact le_add_of_nonneg_right (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
