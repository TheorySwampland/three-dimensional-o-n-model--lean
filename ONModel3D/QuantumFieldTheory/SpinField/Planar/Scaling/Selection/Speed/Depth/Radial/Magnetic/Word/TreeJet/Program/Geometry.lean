module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Program.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Room
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The open word used in each coefficient has the same separation and length bounds as a final word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries Network Network.Diagram
open Forest (children subtree roots)
open Cut (Atom Key Program Scheme)
open scoped Classical Topology

variable {s : Shape} {α β κ : Type} [Fintype κ] {A B : ℝ} {x : Data s}
    {L k j n : ℕ} {H K D M r η ε : ℝ}
    {U : Scheme s α β κ} {P : Program α β}
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (scene Ready Safe Margin Inside)
open QFTInfra.Foundation (radius)
variable {F : Flow.Frame κ} {b : Book κ} {t : F.Tone} {i : Chain (Contact.form t)}

structure Space (b : Book κ) (t : F.Tone) (L j : ℕ) (ε : ℝ) : Prop where
  valid : Valid F.protect F.ratio.val (scene t)
  protect : 2 ≤ F.protect
  wide : F.protect^2 < F.ratio.val
  location : Margin ε b.inner b.outer
  units : ∀ u, Magnetic.Word.Geometry.Allowed u →
    F.period ^ (-(j:ℝ)/3) ≤ Magnetic.Word.Geometry.unit F.ratio.val (scene t) u
  count : full L (Contact.form t) ≤ j
  gram : L+L ≤ j

namespace Space

variable (h : Space b t L j ε)
include h

omit [Fintype κ] in
theorem outer : 1 < F.protect := one_lt_two.trans_le h.protect

omit [Fintype κ] in
theorem ready {w : Contact.Words t} (hw : Safe F.ratio.val ε (scene t) w)
    (hl : w.card ≤ j) : Ready ε t j w :=
  ⟨hw,hl,fun p hp => ⟨h.units p (hw.allowed p hp),
    (Magnetic.Word.Geometry.limits t p (hw.allowed p hp)).2⟩,
    fun p hp q hq => Magnetic.Word.Geometry.diameter t p q (hw.allowed p hp) (hw.allowed q hq)⟩

end Space

namespace Space

variable (h : Space b t L j ε)
include h

omit [Fintype κ] in
theorem checks (hb : (b.scheme (Contact.form t)).Bounded L H)
    {n : ℕ} (hn : n < (Contact.form t).2.2 i+1) :
    (Contact.wall b t i n).Checks (Ready ε t j) := by
  intro v w z
  have hp := ((hb i n hn).outside v).mul ((hb i n hn).inside w)
  exact h.ready (h.location.gram b.base F.ratio.property b.small (scene t) i n hn v w z)
    ((Nat.le_add_right ..).trans ((hp.count z).trans h.gram))

local notation "P" => partialCode (b.scheme (Contact.form t)) F.protect F.ratio.val (scene t)

theorem base (i : Chain (Contact.form t)) :
    Magnetic.Word.Geometry.Guard F.ratio.val ε (scene t) (P i 0)
      (Inside F.ratio.val ε (scene t) ((scene t).2 i).1
        (Magnetic.Word.Geometry.scale F.ratio.val (scene t) i 0 / 2)) := by
  unfold partialCode
  rw [Cut.Wall.packet]
  refine Magnetic.Word.Geometry.merge h.valid h.outer h.wide h.location.positive.le
    (fun k _ => h.location.branch b.base h.valid h.protect h.wide b.small k) ?_
  intro k hk _ hu
  refine Inside.place hu (le_trans ?_ (div_le_div_of_nonneg_left
    (Diagram.positive F.ratio.property (scene t) (first (.inr i))).le two_pos h.protect))
  exact (add_le_add_right (le_mul_of_one_le_left
    (Diagram.positive F.ratio.property (scene t) (last k)).le h.outer.le) _).trans
      (Forest.child_margin h.outer h.wide hk).le

end Space

namespace Space
variable (h : Space b t L j ε)
include h
local notation "P" => partialCode (b.scheme (Contact.form t)) F.protect F.ratio.val (scene t)

theorem partial_guard {n : ℕ} (hn : n < (Contact.form t).2.2 i+1) :
    Magnetic.Word.Geometry.Guard F.ratio.val ε (scene t) (P i n)
      (Inside F.ratio.val ε (scene t) ((scene t).2 i).1
        (Magnetic.Word.Geometry.scale F.ratio.val (scene t) i n / 2)) := by
  cases n with
  | zero => exact h.base i
  | succ n =>
    have ht := h.location.packet b.base (one_le_pow₀ F.period_gt.le) b.small i n
      (by omega : n ≤ (Contact.form t).2.2 i) (h.base i)
    have hh : Magnetic.Word.Geometry.scale F.ratio.val (scene t) i n ≤
        Magnetic.Word.Geometry.scale F.ratio.val (scene t) i (n+1) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (one_le_pow₀ F.period_gt.le) (Nat.le_succ _))
        ((scene t).2 i).2.property.le
    exact ht.mono fun _ hu => hu.mono (div_le_div_of_nonneg_right hh two_pos.le)

theorem row {n : ℕ} (hn : n < (Contact.form t).2.2 i+1) (v : κ) :
    Magnetic.Word.Geometry.Guard F.ratio.val ε (scene t)
      (((Contact.wall b t i n).outside v).mul (P i n)) (fun _ => True) :=
  h.location.pair b.base F.ratio.property i n hn v (h.partial_guard hn)
end Space

omit [Fintype κ] in
theorem full_le (L : ℕ) (t : F.Tone) :
    (full L (Contact.form t) : ℝ) ≤ (1+(Cut.Wall.size L:ℝ))*F.size t := by
  rw [full,Flow.endpoints_form,Flow.marks_form,Nat.cast_add,Nat.cast_mul]
  have hh := mul_le_mul_of_nonneg_right (Layer.count_le t)
    (Nat.cast_nonneg (α := ℝ) (Cut.Wall.size L))
  change (t.val.val.1 : ℝ) + Flow.count t.val.val.2 * (Cut.Wall.size L : ℝ) ≤ _
  linarith only [hh,Contact.endpoints t]

omit [Fintype κ] in
theorem space (hm : Margin ε b.inner b.outer) (L : ℕ)
    (hA : 2 ≤ F.protect) (hB : F.protect^2 < F.ratio.val) :
    ∃ D ≥ (1:ℝ), ∀ t : F.Tone, ∀ j ≥ Meet.Weight.start D (F.size t), Space b t L j ε := by
  obtain ⟨M,hM,h₁⟩ := Magnetic.Word.Geometry.third F
  let E := 1+(Cut.Wall.size L:ℝ)+(L+L:ℕ)
  let D := max M E
  have hd := hM.trans (le_max_left M E)
  refine ⟨D,hd,fun t j hj => ?_⟩
  have hs : 1 ≤ F.size t := Flow.expense_nonneg _ _
  have hx : E*F.size t ≤ j := by
    refine (mul_le_mul_of_nonneg_right (le_max_right M E) (F.size_nonneg t)).trans ?_
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (zero_le_one.trans hd)).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr hj))
  refine ⟨Flow.valid_draw (one_lt_two.trans_le hA).le (one_le_pow₀ F.period_gt.le)
    hB (fun _ => rfl) t.val.property.1,hA,hB,hm,
    h₁ t j ((Layer.later (F.size_nonneg t) (le_max_left M E)).trans hj),?_,?_⟩
  · exact Nat.cast_le (α := ℝ) |>.mp ((full_le L t).trans
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
        (Nat.cast_nonneg (L+L))) (F.size_nonneg t)).trans hx))
  exact Nat.cast_le (α := ℝ) |>.mp ((show ((L+L:ℕ):ℝ) ≤ E by
    unfold E; exact le_add_of_nonneg_left (by positivity)).trans
      ((le_mul_of_one_le_right (by unfold E; positivity) hs).trans hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
