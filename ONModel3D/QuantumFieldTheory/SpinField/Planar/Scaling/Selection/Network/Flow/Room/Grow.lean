module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Domination
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Position
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Add a bounded cluster near one existing item. The two logarithms measure the added smaller scale and the increase of the outer diameter separately. -/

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


def centers (w : Family) (i : Fin w.1) := (w.2 i).center
def units (w : Family) (i : Fin w.1) := (w.2 i).first

theorem append_gap (i : Fin w.1) (hi : ∀ j, radius ((v.2 j).center - (w.2 i).center) ≤ d)
    (hs : (w.2 i).first ≤ d) (hr : 0 < r) (hv : ∀ j, r ≤ (v.2 j).first)
    (hrd : r ≤ d) (hd : d ≤ D) :
    gaps (join w v).2 D ≤ gaps w.2 D +
      (v.1:ℝ) * (unitVolume * (log (d/r) + 3)) := by
  have ha := omega_append (z := centers w) (s := units w) (z' := centers v)
    (s' := units v) (fun i => (w.2 i).first_pos) i hi hs hr hv hrd hd
  rw [Fintype.card_fin] at ha
  refine le_trans ?_ ha
  have he : ∀ j, 0 < Sum.elim (units w) (units v) j :=
    Sum.rec (fun i => (w.2 i).first_pos) (fun i => (v.2 i).first_pos)
  refine omega_dom (z := centers (join w v)) (s := units (join w v))
    (z' := Sum.elim (centers w) (centers v)) ?_ (fun _ => Item.first_pos _) he D
  intro j
  cases j using Fin.addCases with
  | left j =>
    refine ⟨.inl j,?_⟩
    simp only [centers,units,join,Sum.elim_inl,Fin.append_left,le_refl,and_self]
  | right j =>
    refine ⟨.inr j,?_⟩
    simp only [centers,units,join,Sum.elim_inr,Fin.append_right,le_refl,and_self]

theorem breadth_join (i : Fin w.1) (hd : (w.2 i).first ≤ d)
    (hv : ∀ j, radius ((v.2 j).center - (w.2 i).center) ≤ d)
    (hl : ∀ j, (v.2 j).last B ≤ d) :
    breadth B (join w v).2 ≤ breadth B w.2 + 2*d := by
  have hp := (w.2 i).first_pos.trans_le hd
  have hb := breadth_nonneg B w.2
  have hh (a : Fin w.1) (b : Fin v.1) :
      radius ((w.2 a).center - (v.2 b).center) ≤ breadth B w.2 + 2*d := by
    rw [radius_flip]
    linarith only [hp,hv b,distance_le_breadth B w.2 i a,
      triangle (v.2 b).center (w.2 i).center (w.2 a).center]
  refine breadth_le (by positivity) (fun a => ?_) (fun a b => ?_)
  · cases a using Fin.addCases with
    | left a =>
      simp only [join,Fin.append_left]
      linarith only [last_le_breadth B w.2 a,hp]
    | right a =>
      simp only [join,Fin.append_right]
      linarith only [hl a,hp,hb]
  cases a using Fin.addCases <;> cases b using Fin.addCases <;>
    simp only [join,Fin.append_left,Fin.append_right]
  · exact (distance_le_breadth _ _ _ _).trans (le_add_of_nonneg_right (by positivity))
  · exact hh _ _
  · rw [radius_flip]; exact hh _ _
  rename_i a b
  linarith only [triangle (v.2 a).center (w.2 i).center (v.2 b).center,hb,
    radius_flip (w.2 i).center (v.2 b).center,hv a,hv b]

theorem grow (hB : 1 ≤ B) (i : Fin w.1) (hi : ∀ j, radius ((v.2 j).center - (w.2 i).center) ≤ d)
    (hs : (w.2 i).first ≤ d) (hr : 0 < r) (hv : ∀ j, r ≤ (v.2 j).first)
    (hl : ∀ j, (v.2 j).last B ≤ d) (hrd : r ≤ d) (hd : d ≤ L * breadth B w.2)
    (hk : v.1 ≤ k) (hE : log (d/r) ≤ E) (hK : log (1 + 2*L) ≤ K) :
    Bill.Loss k (count v.2)
      (k + (count v.2:ℝ) + gapRate B *
        ((k:ℝ)*(unitVolume * (E+3)) + 8*unitVolume*K)) (bill B (join w v)) (bill B w) := by
  have : Nonempty (Fin w.1) := ⟨i⟩
  have hp := breadth_pos hB w.2
  let D := breadth B w.2 + 2*d
  have hD : d ≤ D := by unfold D; linarith only [hr,hrd,hp]
  have h₀ : breadth B w.2 ≤ D := by unfold D; linarith only [hr,hrd]
  have hd' : log (D/breadth B w.2) ≤ K := by
    refine (Real.log_le_log (by unfold D; have := hr.trans_le hrd; positivity)
      ((div_le_iff₀ hp).mpr ?_ : D/breadth B w.2 ≤ 1 + 2*L)).trans hK
    unfold D
    linarith only [hd]
  have h₁ : gaps (join w v).2 (breadth B (join w v).2) ≤ gaps (join w v).2 D :=
    omega_mono (fun _ => Item.first_pos _) (breadth_join i hs hi hl)
  have h₂ := append_gap i hi hs hr hv hrd hD
  have h₃ : gaps w.2 D ≤ gaps w.2 (breadth B w.2) + 8*unitVolume*log (D/breadth B w.2) :=
    omega_beyond (fun _ => Item.first_pos _) (distance_le_breadth _ _) hp h₀
  have h₄ := mul_le_mul_of_nonneg_left hd' (by have := unitVolume_pos; positivity : 0 ≤ 8*unitVolume)
  have h₅ := mul_le_mul_of_nonneg_left hE unitVolume_pos.le
  have hv' : (v.1:ℝ) ≤ k := Nat.cast_le.mpr hk
  have hu := Real.log_nonneg ((one_le_div hr).mpr hrd)
  have hx := mul_le_mul hv' (show unitVolume*(log (d/r)+3) ≤ unitVolume*(E+3) by
    linarith only [h₅]) (by have := unitVolume_pos; positivity) (Nat.cast_nonneg _)
  have hg : gaps (join w v).2 (breadth B (join w v).2) ≤ gaps w.2 (breadth B w.2) +
      ((k:ℝ)*(unitVolume*(E+3)) + 8*unitVolume*K) := by
    linarith only [h₁,h₂,h₃,h₄,hx]
  refine ⟨Nat.add_le_add_left hk _,(Nat.le_add_right _ _).trans (Nat.le_add_right _ _),?_,?_⟩
  · change count w.2 + count v.2 ≤ count (join w v).2 + _
    rw [count_join]
    exact Nat.le_add_right _ _
  change expense B (join w v).2 ≤ expense B w.2 + _
  rw [expense,expense,Fintype.card_fin,Fintype.card_fin,count_join,
    show ((join w v).1:ℝ) = (w.1:ℝ) + v.1 from Nat.cast_add _ _,Nat.cast_add]
  linarith only [hv',mul_le_mul_of_nonneg_left hg (gapRate_pos B).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
