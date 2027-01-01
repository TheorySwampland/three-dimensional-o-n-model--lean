module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Move one cutoff at a time. Only the new ball above the smaller threshold can increase the integrated gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro

open Finset Network Network.Flow Network.Volume
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {ι : Type} [Fintype ι] {z : ι → Point 2} {r t : ι → ℝ} {D : ℝ}

theorem change_one (hr : ∀ i, 0 < r i) (ht : ∀ i, 0 < t i)
    (i : ι) (h : ∀ j, j ≠ i → t j = r j) (h₁ : t i ≤ r i)
    (h₂ : r i ≤ D) :
    omega z t D ≤ omega z r D + unitVolume * (Real.log (r i/t i) + 3) := by
  let v := fun _ : Unit => z i
  let w := fun _ : Unit => t i
  have h0 : ∀ j, 0 < Sum.elim r w j :=
    Sum.rec (fun j => hr j) (fun _ => ht i)
  have hc (j) : ∃ l, Sum.elim z v l = z j ∧ Sum.elim r w l ≤ t j := by
    by_cases he : j = i
    · subst j
      exact ⟨.inr (),rfl,le_rfl⟩
    exact ⟨.inl j,rfl,le_of_eq (h j he).symm⟩
  refine (omega_dom hc ht h0 D).trans ?_
  have ha := omega_append (z := z) (z' := v) (s' := w) hr i
    (δ := r i) (fun _ => by simp [v,radius,(hr i).le]) le_rfl
    (ht i) (fun _ => le_rfl) h₁ h₂
  simpa only [Fintype.card_unit,Nat.cast_one,one_mul] using ha

theorem cut_change (hr : ∀ i, 0 < r i) (ht : ∀ i, 0 < t i)
    (h₁ : ∀ i, t i ≤ r i) (h₂ : ∀ i, r i ≤ D)
    {B : ℝ} (he : ∀ i, r i / t i = B) :
    omega z t D ≤ omega z r D + Fintype.card ι * (unitVolume * (Real.log B + 3)) := by
  let b := unitVolume * (Real.log B + 3)
  let u (S : Finset ι) (i : ι) := if i ∈ S then t i else r i
  have hp (S : Finset ι) (i : ι) : 0 < u S i := by
    unfold u
    split <;> [exact ht _;exact hr _]
  have aux (S : Finset ι) : omega z (u S) D ≤ omega z r D + S.card*b := by
    induction S using Finset.induction_on with
    | empty =>
      have hu : u ∅ = r := by ext j; simp [u]
      simp [hu]
    | @insert i S hi ih =>
      have h₀ : ∀ j, j ≠ i → u (insert i S) j = u S j := by
        intro j hj
        simp only [u,mem_insert,hj,false_or]
      have hu : u S i = r i := by simp [u,hi]
      have hv : u (insert i S) i = t i := by simp [u]
      have hh := change_one (z := z) (hp S) (hp (insert i S)) i h₀
        (by rw [hv,hu]; exact h₁ i) (D := D) (by rw [hu]; exact h₂ i)
      rw [hu,hv,he] at hh
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc]
      exact hh.trans (add_le_add ih le_rfl)
  have hu : u univ = t := by ext j; simp [u]
  simpa only [hu,card_univ] using aux univ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro
end
