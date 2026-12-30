module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Stage.Charge
import Mathlib.Tactic.Linarith

/-! The full mirror step from a common bound on the previous coarse and fine alarms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Stage

open MeasureTheory Reference Carrier Readout
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Spin (carryWord)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open Real (sqrt)
open scoped Classical

local notation "moveBox" => StatisticalMechanics.move

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {β : Group3 →* Equiv.Perm A} {x y : Layer A} {v : Parameters}
    {K M m r t R : ℕ} {θ ζ U : ℝ} {X Y : Level K}
    {j : Fin (K^2+1)} {e : Bool × Bool} {z : Site}
    {F : Frame v β x m r R θ} {G : Frame v β y m r R θ} {l : ℕ}

theorem Crossing.mirror (h : Crossing F G X Y M t l ζ U j e) (L : Passage v M x y) :
    sqrt (both x.p x.q (box R) (F.pair Y l j e)) ≤ v.d^(6*v.g)*U + v.d^(v.a/3) := by
  have hp := h.plan
  have hn : v.n + m ≤ R := by have := h.next.outer; omega
  have hU := (Real.rpow_nonneg v.rates.pos.le _).trans h.reserve
  have hV : ((box v.n).card:ℝ) ≤ 2*v.C*v.d^(-(1/10:ℝ)) :=
    hp.volume.trans (mul_le_mul_of_nonneg_right (by linarith only [v.rates.one])
      (Real.rpow_nonneg v.rates.pos.le _))
  have hm : moveBox 0 (box m) ⊆ box R := by
    rw [Wall.zero_box]
    exact Critical.Cut.box_subset (by omega)
  have hz : moveBox 0 (box (Y.bands.core j)) ⊆ box v.n := by
    rw [Wall.zero_box]
    exact Critical.Cut.box_subset (by have := h.length; have := h.core; omega)
  have hd : Disjoint (moveBox 0 (box (Y.bands.core j)))
      (moveBox (pole l) (box (Y.bands.core j))) := by
    rw [Wall.zero_box]
    exact pole_separate h.core
  have hf := Lift.reads L.rule h.earlier.read
  exact F.main.mirror (b := Y.bands) (b' := X.bands) (j := j) G.main hp.budget
    F.base.hp F.base.hq F.base.pos F.base.pos' (G.base.pos _) (G.base.pos' _)
    hm hz h.place hd h.old.room hV hU h.next.positive h.next.small h.advance.strict h.old.small
    hp.cap F.skip G.skip (G.crowds hp h.old le_rfl hn) e (F.transfer L Y l j e)
    (fun w => hf.pos (Carrier.extend w)) (fun w => hf.unit (Carrier.extend w))
    (h.gross_first L) (h.gross_second L) h.coarse (h.fine L) h.remote (h.alarm L)

/-- The resulting bound applies at all radii and to all four alarm colours. -/
theorem Frame.step (hp : Plan A v K m t θ ζ) (h : Fits v m r R t X)
    (h' : Fits v m r R t Y) (ha : Advance v M m r t ζ X Y) (L : Passage v M x y)
    (hU : v.d^v.a ≤ U) (hF : F.Priced X U) (hG : G.Priced X U) :
    F.Priced Y (v.d^(5*v.g)*U + v.d^(v.a/4)) := by
  intro j e
  obtain ⟨l,hl,h₀,h₁,h₂,h₃⟩ := ha.height j
  have hs : Crossing F G X Y M t l ζ U j e :=
    ⟨hp,h,h',ha,hl,h₀,h₁,(hF j e).1,(hF j e).2,hG,hU⟩
  have hb := hs.mirror L
  rw [hs.pair.both_eq,Readout.total] at hb
  have hr := hs.earlier.read
  have h₄ := (Real.rpow_nonneg v.rates.pos.le _).trans hU
  exact ⟨F.base.first.step (F.read Y j e) (F.test_carry Y j e) h₁ h₂ h₃ h₄
      ((Real.sqrt_le_sqrt (le_add_of_nonneg_right (hr.expect_nonneg x.q))).trans hb),
    F.base.second.step (F.read Y j e) (F.test_carry Y j e) h₁ h₂ h₃ h₄
      ((Real.sqrt_le_sqrt (le_add_of_nonneg_left (hr.expect_nonneg x.p))).trans hb)⟩

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
