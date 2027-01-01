module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Error
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Both the original site and its parent lie in the same
auxiliary panel. The test in the residual child cell uses only
the additional block radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset

open Filter Asymptotics Reference MeasureTheory NonGaussian
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update.Ring (Step Physical)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Meet.Reading (positive)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m B n t k d a j : ℕ} {K : Channel (width m) A} {q : ℕ → ℕ → Letters A}
    {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K} {κ η ε δ : ℝ}
    {l : Filter ℕ} {R S L : ℕ → ℕ} {hq : ∀ s i, Lower (q s i) κ} {hκ : 0 < κ}

open Integrability (Strong Fine Rows)
open Meet.Green (discount discount_pos)
open Update.Dual (Priced reading)
open Update.Ring (input)
open Chain.Scale.Report.Gain.Carrier (Decays)

variable [NormedAddCommGroup X] {V W : Rows A X S} {p : ℕ → ℕ → Letters A}
    {u : ℕ} {hν : IsFreeBoundaryState betaChi ν}

open Translate (Margin place)
open Update (Layers posterior)
open Update.Ring (span)
open Reverse (Test Row normAt lift)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside add_inside)
open Recovery.Layer.Band.Tree (combine le_combine)
open Critical.Cut (box_subset)
local notation "τ" => StatisticalMechanics.move

variable [Nonempty A] {r M N o : ℕ} {P Q : Letters A} {F : Row A N}
    {H : Layers A} {T E z : ℝ} {v : Site}

theorem covers (hs : 2*extent m d B o ≤ N)
    (hv : v ∈ box (spread B o)) (hm : M ≤ room (wider B) o) :
    τ v (box M) ⊆ box N ∧ τ (width m • v) (box M) ⊆ box N := by
  have hu := Translate.geometry m d (spread B o) (le_refl M)
  have hh : Translate.size m d (spread B o) M ≤ N :=
    (size_le hm).trans (by omega)
  have h₂ := (Nat.mul_le_mul_left 2 (size_le hm)).trans hs
  exact ⟨move_inside hv (by omega),(Translate.range_move m M hv).trans
    (box_subset (hu.2.2.2.2.1.trans hh))⟩

theorem child (hm : 0 < m) (hv : v ∈ box (spread B o)) :
    ∃ p r : Site, p ∈ box (spread B o) ∧ r ∈ box m ∧ v = width m • p+r := by
  obtain ⟨p,r,hp,hr,h⟩ := parent (t := B*o) hm
    (Critical.Cut.box_subset (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)) hv)
  exact ⟨p,r,hp,hr,h⟩

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem translated (m : ℕ) {p r : Site}
    (h : τ (width m • p+r) (box n) ⊆ box N) (hr : r ∈ box m)
    (hp : τ (width m • p) (box (m+n)) ⊆ box N) (f : Test A n) :
    place h f = place hp (place (move_inside hr le_rfl) f) :=
  (Translate.place_twice _ _ h f).symm

theorem margin (m n d o : ℕ) :
    Margin d (m+n) (after m d n o) ∧ o^2 ≤ after m d n o := by
  have hi := Nat.le_mul_of_pos_left (n+m) (Update.Ring.span_pos d)
  unfold after depth Margin
  rw [Nat.add_comm m n]
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset
end
