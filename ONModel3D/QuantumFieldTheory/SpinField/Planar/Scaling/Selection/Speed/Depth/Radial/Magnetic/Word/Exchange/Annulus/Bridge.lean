module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Annulus.Contain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Annulus.Opening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Charge the extra parent level to the fine depth and check both height cutoffs at that depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

set_option maxHeartbeats 1200000

open Critical Filter Finset Real Reference TreeJet WordJet
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open Survey (extentBox thickness shell Index stop ring)
open Layout (budget diameter inner outer)
open Expense (Position pointKernel)
open Recovery.Layer.Band.Tree (extent combine)
open Selection.Return.Local.Digit.Hole (ancestor)
open Meet.Erase (inputs)
open scoped Classical Topology

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m g j d t H : ℕ} {K : Channel (width m) A}
    {p u x : Site} {a a' : Signal.Mark} {ρ : Spacing}
    {P : Kernel (↥(box (extentBox m j)) → A) I}
    {V : Kernel (↥(box (extentBox m j)) → A) J}
local notation "S" => box (extentBox m j)
local notation "B" => budget m 1
local notation "c" => Entry.cost 1 j
local notation "D" => (inner m j d p : Set Site)

variable {w w' : List Signal.Mark}
namespace Annulus

local notation "h₀" => thickness 4 j
local notation "h₁" => thickness 4 (j+1)
variable (h : Expense.Record K g j w) (h' : Expense.Record K g (j+1) w')
    (i : Index w) (i' : Index w')
local notation "x₀" => w.get i
local notation "x₁" => w'.get i'
local notation "t₀" => stop m g h₀ (Prod.fst (Prod.snd x₀))
local notation "t₁" => stop m g h₁ (Prod.fst (Prod.snd x₁))
local notation "u₀" => centerAt m g h₀ x₀
local notation "u₁" => centerAt m g h₁ x₁
local notation "d₁" => diameter ρ x₁
local notation "p₁" => Prod.fst x₁

include h in
theorem limit (i : Index w) :
    (thickness 4 j:ℝ) ≤ exp (B*(j:ℝ)) := by
  refine le_trans ?_ (Layout.extent_le m 1 (by have := h.large'; omega))
  have ht : thickness 4 j ≤ (w.get i).2.1 :=
    ((Nat.le_mul_of_pos_left _ h.positive).trans (Nat.le_mul_of_pos_left _
      (width_pos _))).trans (h.parcel.gaps.2.2.2 i).1
  exact Nat.cast_le.mpr (ht.trans ((h.upper i).trans (Nat.mul_le_mul_right _ (by omega))))

include h in
theorem height : (j+1)^3 ≤ thickness 4 j := by
  have hb := h.base
  have hj := h.large
  rw [thickness,max_eq_right (by omega)]
  refine (Nat.pow_le_pow_left (by omega : j+1 ≤ 2*j) 3).trans ?_
  rw [mul_pow,pow_succ' _ 3]
  exact Nat.mul_le_mul_right _ (by norm_num; omega)

include h' in
theorem fine_fit (z : Position m (j+1) d₁ p₁) (hg : 128 ≤ (g:ℝ)*ρ.val) :
    Fits m (j+1) d₁ p₁ t₁ h₁ u₁ :=
  ⟨z,by
    rw [thickness,max_eq_right (by omega)]
    exact Nat.pow_le_pow_right (by omega) (by decide),
    limit h' i',(h'.single i').depth,(h'.single i').card,fine_inside h' i' z hg⟩

include h h' in
theorem coarse_fit (z : Position m (j+1) d₁ p₁) (hg : 128 ≤ (g:ℝ)*ρ.val)
    (hoff : ‖p₁-width m • x₀.1‖ ≤ 2*(width m:ℝ))
    (hl : width m*x₀.2.1 ≤ x₁.2.1) :
    Fits m (j+1) d₁ p₁ (t₀+1) h₀ u₀ := by
  refine ⟨z,height h,(limit h i).trans (Real.exp_le_exp.mpr ?_),
    Nat.succ_le_succ (h.single i).depth,
    (h.single i).card.trans (Nat.pow_le_pow_left (Nat.le_succ j) _),
    coarse_inside h h' i i' z hg hoff hl⟩
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ j)) (Nat.cast_nonneg _)

theorem parent {x : Site} (hc : Meet.Mixing.Interior K)
    (hx : x ∈ Entry.support K (0,{a.1})) : ancestor m 1 x = a.1 :=
  mem_singleton.mp (Survey.inputs_ancestor hc (n := 0) hx)

theorem center_inside (m g H : ℕ) (a : Signal.Mark) :
    a.1 ∈ district m (stop m g H a.2.1) (centerAt m g H a) (H/2) := by
  rw [mem,centerAt,sub_self,mem_box_norm,norm_zero]
  positivity

theorem child (hc : Meet.Mixing.Interior K)
    (hoff : ‖p-width m • a.1‖ ≤ 2*(width m:ℝ))
    (hx : x ∈ Entry.support K (0,{a.1})) :
    ‖x-p‖ ≤ 4*(width m:ℝ) := by
  have hh := tile m x
  rw [parent hc hx] at hh
  refine (norm_sub_le_norm_sub_add_norm_sub x (width m • a.1) p).trans ?_
  rw [norm_sub_rev _ p]
  linarith only [hoff,hh,Nat.cast_nonneg (α := ℝ) (width m)]

theorem letter (hc : Meet.Mixing.Interior K) (z : Position m j d p)
    (hoff : ‖p-width m • a.1‖ ≤ 2*(width m:ℝ)) :
    Entry.Single K j c S {y | ‖y-p‖ ≤ 4*(width m:ℝ)} (0,{a.1}) := by
  refine ⟨z.positive,?_,fun _ hx => z.window (Expense.Position.narrow
    (z.offset (child hc hoff hx))),fun _ hx => child hc hoff hx⟩
  exact (card_singleton a.1).le.trans (one_le_pow₀ z.positive)

end Annulus

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
