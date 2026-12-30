module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One linear threshold suffices for the geometry of every ordinary
factor, including the constituent words of every inverse matrix
entry. The threshold is independent of the expansion degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry

open Network Diagram Cut
open QFTInfra.Foundation (Point radius)
open Finset
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Flow.Frame κ} {a b ε : ℝ}
    {c : κ → Eliminate.Label a b →₀ ℝ} {d : κ → Mobius.Table.Outside →₀ ℝ}

structure Ready (ε : ℝ) (t : F.Tone) (j : ℕ) (w : Multiset (Atom (Contact.form t))) : Prop where
  safe : Safe F.ratio.val ε (scene t) w
  length : w.card ≤ j
  units : ∀ p ∈ w, F.period ^ (-(j:ℝ)/3) ≤ unit F.ratio.val (scene t) p ∧
    unit F.ratio.val (scene t) p ≤ F.period
  positions : ∀ p ∈ w, ∀ q ∈ w, radius
    (loc F.ratio.val (scene t) p - loc F.ratio.val (scene t) q) ≤ 9*F.period

def Suitable (ε Δ : ℝ) (c : κ → Eliminate.Label a b →₀ ℝ)
    (d : κ → Mobius.Table.Outside →₀ ℝ) (t : F.Tone) (j : ℕ) : Contact.Slot t → Prop
  | .inl w => Ready ε t j w
  | .inr (i,m,_,_) =>
    m < (Contact.form t).2.2 i + 1 ∧
    let W := (scheme Δ c d (Contact.form t)).wall i m
    ∀ k l z, Ready ε t j (((W.outside k).mul (W.inside l)).free z)

private theorem word_le {α β : Type} {P : Program α β} {i : P.I} {w : Multiset α}
    (h : Sum.inl w ∈ P.factors i) : w.card ≤ P.size i := by
  rcases Multiset.mem_cons.mp h with h | h
  · obtain rfl := Sum.inl.inj h
    exact Nat.le_add_right _ _
  obtain ⟨z,hz⟩ := Multiset.exists_cons_of_mem h
  rw [Program.size,hz,Multiset.map_cons,Multiset.sum_cons,Cut.length]
  omega

theorem Margin.ready (h : Margin ε c d) (Δ : ℝ) (hA : 2 ≤ F.protect)
    (hB : F.protect^2 < F.ratio.val) (hb : b ≤ 1/4) :
    ∃ D ≥ (1:ℝ), ∀ t : F.Tone, ∀ j ≥ Meet.Weight.start D (F.size t), ∀ i,
      ∀ v ∈ (Contact.program Δ c d t).factors i, Suitable ε Δ c d t j v := by
  obtain ⟨M,hM,h₁⟩ := third F
  obtain ⟨L,H,h₂⟩ := scheme_bound Δ c d
  let E : ℝ := 1 + Cut.Wall.size L + (L+L:ℕ)
  let D := max M E
  have hD : 1 ≤ D := hM.trans (le_max_left _ _)
  have ha : 1 < F.protect := one_lt_two.trans_le hA
  refine ⟨D,hD,fun t j hj i v hv => ?_⟩
  have hx : Valid F.protect F.ratio.val (scene t) :=
    Flow.valid_draw ha.le (one_le_pow₀ F.period_gt.le) hB (fun _ => rfl) t.val.property.1
  have he : E * F.size t ≤ j := by
    refine (mul_le_mul_of_nonneg_right (le_max_right M E) (F.size_nonneg t)).trans ?_
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (zero_le_one.trans hD)).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr hj))
  have hs : 1 ≤ F.size t := Flow.expense_nonneg _ _
  have h₃ (w : Multiset (Atom (Contact.form t))) (hw : Safe F.ratio.val ε (scene t) w)
      (hl : w.card ≤ j) : Ready ε t j w := by
    have hm := (Layer.later (F.size_nonneg t) (le_max_left M E)).trans hj
    exact ⟨hw,hl,fun p hp => ⟨h₁ t j hm p (hw.allowed p hp),(limits t p (hw.allowed p hp)).2⟩,
      fun p hp q hq => diameter t p q (hw.allowed p hp) (hw.allowed q hq)⟩
  have hg := (h.program Δ hx hA hB hb).factors i v hv
  rcases v with w | ⟨i',m,k,l⟩
  · refine h₃ w hg ((word_le hv).trans (((h₂ _).program hx ha hB).count i |>.trans ?_))
    rw [Flow.endpoints_form,Flow.marks_form]
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_add,Nat.cast_mul]
    have h₄ := mul_le_mul_of_nonneg_right (Layer.count_le t)
      (Nat.cast_nonneg (α := ℝ) (Cut.Wall.size L))
    change (t.val.val.1 : ℝ) + Flow.count t.val.val.2 * (Cut.Wall.size L : ℝ) ≤ _
    unfold E at he
    linarith only [he,h₄,Contact.endpoints t,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (L+L)) (F.size_nonneg t)]
  change m < (Contact.form t).2.2 i' + 1 at hg
  refine ⟨hg,fun k' l' z => h₃ _ (h.gram Δ F.ratio.property hb (scene t) i' m hg k' l' z) ?_⟩
  have hw := h₂ (Contact.form t) i' m hg
  have hi := ((hw.outside k').mul (hw.inside l')).count z
  refine (Nat.le_add_right _ _).trans (hi.trans ?_)
  apply Nat.cast_le (α := ℝ) |>.mp
  exact (show ((L+L:ℕ):ℝ) ≤ E by unfold E; exact le_add_of_nonneg_left (by positivity)).trans
    ((le_mul_of_one_le_right (by unfold E; positivity) hs).trans he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry
end
