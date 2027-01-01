module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Native
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Horizon.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Control
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Fit the enlargements required by a native bound inside every visited training panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center

open Finset Filter Real Reference Meet
open Meet.Weight (actual)
open Meet.Taylor (table)
open Shift.Scale (panel)
open Recovery.Letter (Word)
open Actual.Jet (Fields Laws)
open Meet.Reading (positive)
open WordJet
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X]
    {q : ℕ → ℕ → Letters A} {κ : ℝ} {hκ : 0 < κ} {hq : ∀ s i, Lower (q s i) κ}
    {Y : Fields X q} {R S : ℕ → ℕ} {F : Laws A X S} {k B r : ℕ}
    {l g : Filter ℕ} {a w J : ℕ → ℝ}

def At (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (R : ℕ → ℕ)
    (Y : Fields X q) (F : Laws A X S) (s n k r : ℕ) (δ : ℝ) :=
  ∀ hn : n ≤ S s, ∀ x : X, ‖x‖ ≤ 1 →
    Ticket (q s (R s)) (positive (hq s (R s)) hκ) n
      (Advance.panel_read hκ hq F s x (R s) hn)
      (fun i => Field.tableAt hκ hq R Y s i x) k r δ

theorem At.weaken {s n r' : ℕ} {δ ε : ℝ}
    (h : At hκ hq R Y F s n k r δ)
    (hr : 0 < r) (hr' : r ≤ r') (hδ : 2*δ ≤ ε) :
    At hκ hq R Y F s n k r' ε := by
  intro hn x hx D hD g hg
  have hD' := zero_lt_one.trans_le hD
  exact (h hn x hx (2*D) (by linarith) g
    (Advance.weaken hg hD' le_rfl hr hr')).trans ((by ring : 2*D*δ = D*(2*δ)).trans_le
      (mul_le_mul_of_nonneg_left hδ hD'.le))

theorem Native.place (h : Native g hκ hq R Y F k)
    (hw : Horizon.Wide g l w J a R S) (B : ℕ) :
    ∃ r : ℕ, 2 ≤ r ∧ ∀ P : ℕ, ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s →
      At hκ hq R Y F (move i s) (panel a (B+1) s) k r (a s^P) := by
  obtain ⟨r,m,d,L,hr,hm,C,hC,c,hc,h⟩ := h
  have hb : 1 ≤ B+1 := by omega
  refine ⟨r,hr,fun P => ?_⟩
  filter_upwards [hw.supply B hb hm L 0,hw.pay B hb m hC.le hc d P,hw.move_eventually h B]
    with s ht hp he i hi hn x hx D hD g hg
  have hu := ht i hi
  have h₀ := he i hi x hx (panel a (B+1) s) (Horizon.outer a (B+1) m s)
    (Horizon.span R a (B+1) s i) hn hu.1 (min_le_left _ _) (min_le_right _ _)
    le_rfl hu.2.2.2
  exact (h₀ D hD g hg).trans (mul_le_mul_of_nonneg_left (hp i hi) (zero_le_one.trans hD))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center
end
