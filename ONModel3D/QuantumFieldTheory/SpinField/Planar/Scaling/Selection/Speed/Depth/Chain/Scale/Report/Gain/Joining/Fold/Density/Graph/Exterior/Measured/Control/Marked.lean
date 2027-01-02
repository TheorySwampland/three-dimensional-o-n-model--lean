module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Control.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Empty
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Place every nonempty marked and unmarked word under the same size, time and physical-origin bounds. Empty words are admitted by the separate vacuum identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Control

open Finset Network Network.Flow
open Flow.Mark (Book Space)
open Flow.Mark.Book (sphere)
open Fold.Time (height extent Fits Enclosed)
open Real (exp log)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {w : Flow.Family} {q : Sphere}
    {R B W : ℝ} {n : ℕ}

open Magnetic.Word.Geometry (Allowed scene loc)
open QFTInfra.Foundation (Point radius)

variable {v : Flow.Family} {t t₀ : F.Tone} {z c : Point 2} {a : ℤ}


theorem marked (hf : Fit F) (hp : Flow.Slot.Placement F (1/3)) (e : Room.Enclosure F w q)
    (hR : 2 ≤ R) (ha : |(a:ℝ)| ≤ R) (he : extent F (w,q) ≤ R)
    (hw : expense F.ratio.val (pad w q).2 ≤ R)
    (hc : radius (z+F.period^a • q.1-Limb.origin t₀) ≤ exp R) :
    let H := allowance F * (reserve F * R)
    Placed t₀ z a w H ∧
      ∀ i : Fin F.ends.count, ∀ n : ℕ, (n:ℝ) ≤ R →
        Placed t₀ z a (Flow.join w (F.crown i ((w,q),n))) H ∧
        Placed t₀ z a (F.crown i ((w,q),n)) H := by
  intro H
  obtain ⟨h₁,h₂,h₃⟩ := generous F (one_le_two.trans hR)
  have hr : R ≤ reserve F * R := (le_add_of_nonneg_right zero_le_one).trans h₁
  have hr' := (one_le_two.trans hR).trans hr
  have hq := (Time.fits_pad F w q).mono he
  have hu := (Time.enclosed_pad F w q).mono (he.trans hr)
  have hv := hc.trans (Real.exp_le_exp.mpr hr)
  refine ⟨placed hr' (ha.trans hr) hu ?_ hv e.proper,fun i n hn => ?_⟩
  · have h : expense F.ratio.val w.2 ≤ expense F.ratio.val (pad w q).2 + 1 :=
      (Room.pad_loss w q F.ratio.val).size
    exact h.trans ((add_le_add hw le_rfl).trans h₁)
  have hy := (outside F hq i n w).mono (h₃ i n hn)
  have hm := (size hf w q i n).trans ((add_le_add hw le_rfl).trans (h₂ n hn))
  have hs := size hf Flow.vacant q i n
  rw [Flow.Joint.Density.Annulus.vacant_join] at hs
  have hs' := hs.trans ((add_le_add ((Room.vacant_size _ _).trans hR) le_rfl).trans (h₂ n hn))
  exact ⟨placed hr' (ha.trans hr) (hu.join hy) hm hv (e.crown hf hp i n),
    placed hr' (ha.trans hr) hy hs' hv (Room.crown_proper hf hp e.power w i n)⟩

theorem unmarked (hf : Fit F) (hp : Flow.Slot.Placement F (1/3))
    (hR : 2 ≤ R) (ha : |(a:ℝ)| ≤ R)
    (hc : radius (z-Limb.origin t₀) ≤ exp R)
    (i : Fin F.ends.count) (n : ℕ) (hn : (n:ℝ) ≤ R) :
    Placed t₀ z a (F.vacantChain i n) (allowance F * (reserve F * R)) := by
  have e := Flow.Joint.Density.Annulus.vacant_enclosure (F := F)
    (g := Frame.unit) ⟨0,(zpow_zero _).symm⟩
  have he : extent F (Flow.vacant,Frame.unit) ≤ R := by
    have h₀ : Fits 0 Frame.unit := by change |log 1| ≤ 0; simp
    have h : Enclosed F 0 Frame.unit.1 Flow.vacant := fun i => Fin.elim0 i
    have hh := (h.pad h₀).bound le_rfl
    exact hh.trans (by linarith only [Real.log_le_sub_one_of_pos two_pos,hR])
  have hh : radius (z + F.period^a • Frame.unit.1 - Limb.origin t₀) ≤ exp R := by
    simpa only [Frame.unit,smul_zero,add_zero] using hc
  exact ((marked hf hp e hR ha he ((Room.vacant_size _ _).trans hR) hh).2 i n hn).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Control
end
