module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Mesh.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Local.Dominate
import Mathlib.Tactic.Linarith

/-! The exterior of the common chart has finite ordinary information
with the entire upper disk. This survives any bounded preparation in
that exterior without a lower bound on the prepared vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Mesh

open Set Metric
open Refined.Cell (tile tile_mem code code_mem algebra Resolves Fine)
open Refined.Transverse (Circles)
open UniqueCFT.Entropy.PulseWord.Algebra

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {V E : Set ℂ} {r b q p u t c : ℝ} {N k n j : ℕ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H}

open UniqueCFT.Entropy.Isolated (ExteriorFinite)

theorem annular (h : Seamless M) (hw : ∀ A, IsOpen A → Set.Nonempty A → Cyclic (M A) Ω)
    (hq : 0 < q) (hr : q < r) :
    Cyclic (truncateRail (M (ball (0:ℂ) r)) (M (ball 0 q))) Ω := by
  have he : (ball (0:ℂ) r \ closedBall 0 q).Nonempty := by
    obtain ⟨t,ht,hu⟩ := exists_between hr
    have hd : ‖(t:ℂ)‖ = t := by
      rw [Complex.norm_real,Real.norm_of_nonneg (hq.trans ht).le]
    exact ⟨_,mem_ball_zero_iff.mpr (hd.trans_lt hu),
      fun he => ht.not_ge (hd.ge.trans (mem_closedBall_zero_iff.mp he))⟩
  exact (hw _ (isOpen_ball.sdiff isClosed_closedBall) he).mono
    (le_meet.mpr ⟨h.planar.isotone sdiff_subset,
      h.planar.locality (disjoint_left.mpr fun _ hx hy => hx.2 (ball_subset_closedBall hy))⟩)

theorem inside [TopologicalSpace.SeparableSpace H] (h : Seamless M)
    (hw : ∀ A, IsOpen A → Set.Nonempty A → Cyclic (M A) Ω)
    (hf : ExteriorFinite Ω M) (hΩ : ‖Ω‖ = 1)
    (hq : 0 < q) (hr : q < r) (Y : H →L[ℂ] H)
    (hy : Y ∈ (M (ball 0 r)).commutant) (hx : ‖Y Ω‖ = 1) :
    Reading.Inside M (ball 0 r) (Y Ω) Ω (ball 0 q) := by
  have he : (closure (ball (0:ℂ) r))ᶜ.Nonempty :=
    Set.ne_empty_iff_nonempty.mp (by simpa using
      (show Bornology.IsBounded (ball (0:ℂ) r) from isBounded_ball).isCompact_closure.ne_univ)
  have hc := (hw _ isClosed_closure.isOpen_compl he).mono
    (h.planar.locality (disjoint_compl_left.mono_right subset_closure))
  have hg := hf (ball 0 q) (ball 0 r) isOpen_ball isBounded_ball isOpen_ball
    ⟨0,mem_ball_self (hq.trans hr)⟩ (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball hr))
  have hl := h.planar.isotone (ball_subset_ball (x := (0:ℂ)) hr.le)
  have hs := Local.prepared_gap (UniqueCFT.Entropy.PulseWord.Algebra.vacuum hΩ)
    (h.planar.matrix _ isOpen_ball isBounded_ball)
    (h.planar.matrix _ isOpen_ball isBounded_ball)
    hl hc (annular h hw hq hr) hg hy hx
  have hd : Apart (M (ball 0 r)).commutant (M (ball 0 q)) := anti hl
  exact ⟨hs.swap hx hd.symm,hg.swap hΩ hd.symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Mesh
end
