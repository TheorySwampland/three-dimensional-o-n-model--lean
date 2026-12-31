module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Bill
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Subfamilies and fragments with the same centers, later start and earlier end can only decrease the gap integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}

structure Before (B : ℝ) (i j : Item) : Prop where
  center : i.center = j.center
  first : j.first ≤ i.first
  last : i.last B ≤ j.last B

def Below (B : ℝ) (v w : Family) : Prop := ∀ i, ∃ j, Before B (v.2 i) (w.2 j)

variable {a b d₀ : Item}

theorem Before.refl (B : ℝ) (a : Item) : Before B a a := ⟨rfl,le_rfl,le_rfl⟩

theorem Before.trans (h : Before B a b) (g : Before B b d₀) : Before B a d₀ :=
  ⟨h.center.trans g.center,g.first.trans h.first,h.last.trans g.last⟩

theorem Fragment.before (h : Fragment A B a b) : Before B a b :=
  ⟨h.same,h.first,h.last⟩

theorem Below.refl (B : ℝ) (w : Family) : Below B w w :=
  fun i => ⟨i,Before.refl _ _⟩

theorem Below.trans (h : Below B u v) (g : Below B v w) : Below B u w := by
  intro i
  obtain ⟨j,hj⟩ := h i
  obtain ⟨l,hl⟩ := g j
  exact ⟨l,hj.trans hl⟩

theorem Below.left (B : ℝ) (v w : Family) : Below B v (join v w) := by
  intro i
  exact ⟨Fin.castAdd _ i,by simp only [join,Fin.append_left]; exact Before.refl _ _⟩

theorem Below.right (B : ℝ) (v w : Family) : Below B w (join v w) := by
  intro i
  exact ⟨Fin.natAdd _ i,by simp only [join,Fin.append_right]; exact Before.refl _ _⟩

theorem Below.join (h : Below B u w) (g : Below B v w) : Below B (Flow.join u v) w := by
  intro i
  cases i using Fin.addCases with
  | left i => simpa only [Flow.join,Fin.append_left] using h i
  | right i => simpa only [Flow.join,Fin.append_right] using g i

theorem Below.pad (h : Below B u w) (s : Sphere) : Below B (Flow.pad u s) (Flow.pad w s) :=
  (h.trans (Below.left _ _ _)).join (Below.right _ _ _)

theorem Below.dist (h : Below B v w) (i j : Fin v.1) :
    radius ((v.2 i).center - (v.2 j).center) ≤ breadth B w.2 := by
  obtain ⟨a,ha⟩ := h i
  obtain ⟨b,hb⟩ := h j
  rw [ha.center,hb.center]
  exact distance_le_breadth _ _ _ _

theorem Below.diameter (h : Below B v w) : breadth B v.2 ≤ breadth B w.2 := by
  refine breadth_le (breadth_nonneg _ _) (fun i => ?_) h.dist
  obtain ⟨a,ha⟩ := h i
  exact ha.last.trans (last_le_breadth _ _ _)

theorem Below.gap (h : Below B v w) (D : ℝ) : gaps v.2 D ≤ gaps w.2 D := by
  refine omega_dom (fun i => ?_) (fun _ => Item.first_pos _) (fun _ => Item.first_pos _) D
  obtain ⟨a,ha⟩ := h i
  exact ⟨a,ha.center.symm,ha.first⟩

theorem Below.loss (h : Below B v w) (hi : v.1 ≤ w.1 + k) (hj : w.1 ≤ v.1 + k)
    (hm : count v.2 ≤ count w.2) (hn : count w.2 ≤ count v.2 + k) :
    Bill.Loss k 0 k (bill B v) (bill B w) := by
  have hd : gaps v.2 (breadth B v.2) ≤ gaps w.2 (breadth B w.2) := (omega_mono (z := fun i => (v.2 i).center) (s := fun i => (v.2 i).first)
    (fun i => (v.2 i).first_pos) h.diameter).trans (h.gap _)
  have he := mul_le_mul_of_nonneg_left hd (gapRate_pos B).le
  refine ⟨hi,hj,hn,?_⟩
  change expense B v.2 ≤ expense B w.2 + _
  rw [expense,expense,Fintype.card_fin,Fintype.card_fin]
  have hc : (v.1:ℝ) ≤ w.1 + k := by exact_mod_cast hi
  linarith only [hc,he,(Nat.cast_le.mpr hm : (count v.2:ℝ) ≤ count w.2)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
