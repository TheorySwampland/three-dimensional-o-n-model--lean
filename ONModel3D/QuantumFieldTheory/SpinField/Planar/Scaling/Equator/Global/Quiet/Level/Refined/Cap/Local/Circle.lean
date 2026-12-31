module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Local.Ladder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Belt.Display
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith

/-! Cyclicity for the disks and annuli in the physical chart.
Only cyclicity on open balls of positive radius is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Refined.Surface (State)
open scoped Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {κ s r t a i b o : ℝ} {c : ℂ} {E : Set ℂ}

local notation "P" => placed (planeNet G.net) s

theorem cyclic (h : State G x s) (ho : IsOpen E) (hn : E.Nonempty) :
    Cyclic (P E) G.vacuum := by
  obtain ⟨z,hz⟩ := hn.image (fun z => s • z)
  obtain ⟨r,hr,hi⟩ := isOpen_iff.mp (ho.smul₀ h.scale.ne') z hz
  obtain ⟨ht,_⟩ := h.circles z r hr
  have he : Cyclic (planeNet G.net (ball z r)) G.vacuum := ht.1
  exact he.mono (h.net.planar.isotone hi)

theorem annulus (h : State G x s) (hr : 0 < r) (ht : r < t) (c : ℂ) :
    Cyclic (truncateRail (P (ball c t)) (P (ball c r))) G.vacuum := by
  have he : (ball c t \ closedBall c r).Nonempty := by
    obtain ⟨u,hu,hv⟩ := exists_between ht
    have hd : dist (c+(u:ℂ)) c = u := by
      rw [dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hr.trans hu)]
    exact ⟨_,mem_ball.mpr (hd.trans_lt hv),fun he => hu.not_ge (hd.ge.trans (mem_closedBall.mp he))⟩
  have m := (h.net.placed h.scale).planar
  exact (cyclic h (isOpen_ball.sdiff isClosed_closedBall) he).mono
    (le_meet.mpr ⟨m.isotone sdiff_subset,
      m.locality (disjoint_left.mpr fun _ hx hy => hx.2 (ball_subset_closedBall hy))⟩)

theorem ladder (h : State G x s) (g : Pair P κ c b a i o) :
    Ladder (P (ball c i)) (P (ball c b)) (P (ball c o)) G.vacuum ∧ Cyclic (P (ball c i)) G.vacuum := by
  have m := (h.net.placed h.scale).planar
  have he : (closure (ball c o))ᶜ.Nonempty :=
    Set.ne_empty_iff_nonempty.mp (by simpa using (show Bornology.IsBounded (ball c o) from isBounded_ball).isCompact_closure.ne_univ)
  have h₁ := g.cuts.lower
  have h₂ := g.cuts.upper
  exact ⟨⟨m.isotone (ball_subset_ball h₁.le),m.isotone (ball_subset_ball h₂.le),
    m.matrix _ isOpen_ball isBounded_ball,m.matrix _ isOpen_ball isBounded_ball,
    m.matrix _ isOpen_ball isBounded_ball,(cyclic h isClosed_closure.isOpen_compl he).mono
      (m.locality (disjoint_compl_left.mono_right subset_closure)),
    annulus h g.cuts.pos h₁ c,annulus h g.target.positive h₂ c⟩,
    cyclic h isOpen_ball ⟨c,mem_ball_self g.cuts.pos⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local
