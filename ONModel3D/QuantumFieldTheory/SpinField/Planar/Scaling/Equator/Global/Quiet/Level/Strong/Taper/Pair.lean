module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Display
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Edge.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Select
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Tip
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! A common endpoint family works for every admissible cut.
The total payment for displaying both pieces is twice the transverse
price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper

open Real Set Metric
open Strong.Chord
open Hinge (wall)
open scoped ENNReal

variable {p s b t r v e a : ℝ} {z : ℂ}


open UniqueCFT.Entropy.PulseWord.Algebra (Vacuum Cyclic chargeAt join Apart)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {T d C : ℝ}

local notation "𝓜" => planeNet G.net


open Strong.Opening (Endpoints exterior frameCharge endpointSum)

def dir (i : Fin 2) : ℝ := if i = 0 then 1 else -1

theorem dir_abs (i : Fin 2) : |dir i| = 1 := by
  unfold dir
  split <;> norm_num

theorem dir_pair (i j : Fin 2) (h : i ≠ j) : dir j = -dir i := by
  fin_cases i <;> fin_cases j <;> norm_num [dir] at *

namespace Wide

variable (h : Wide p b)
include h

theorem endpoints (m : Seamless 𝓜) (hs : s ∈ Ioo (0:ℝ) b) :
    Endpoints 𝓜 (distance p) (cut p b) b s (frame p b ∘ dir) (view p b s ∘ dir) := by
  refine ⟨⟨fun _ => isOpen_ball,fun i => Refined.Cell.disk m (hub p b (dir i))
    (show 0 < 24*(1000*b) by linarith only [h.pos]),
    fun _ => isOpen_ball.inter (open_slit p b s),fun i => h.within s (dir i),
    fun i => h.remote (dir_abs i) hs.1,?_⟩,?_⟩
  · intro i j hi
    have ha := h.apart (dir_abs i)
    rw [← dir_pair i j hi] at ha
    exact ha.symm.mono_left ((h.within s (dir j)).trans inter_subset_left)
  intro z hd hu hc
  rcases h.covered hs hd hu hc with hz|hz
  · exact ⟨0,hz⟩
  exact ⟨1,hz⟩

theorem fee (hs : s ∈ Ioo (0:ℝ) b)
    (hh : Edge.Measures x 𝓜 1000000 b (1/100000) 2 C) (he : |e| = 1) :
    frameCharge x 𝓜 (exterior (slit p b s)) (frame p b e) (view p b s e) ≤
      ENNReal.ofReal C := by
  exact (h.local_sides he hs).fee hh
    ((h.hub_site he).center.trans (by linarith only [h.size.2]))
    (by linarith only [h.pos]) (isOpen_ball.inter (open_slit p b s))
    (h.view_small s e) ((Hinge.outside_disjoint _).mono_right inter_subset_right)

theorem pair_fee (hs : s ∈ Ioo (0:ℝ) b) (hC : 0 ≤ C)
    (hh : Edge.Measures x 𝓜 1000000 b (1/100000) 2 C) :
    endpointSum x 𝓜 (distance p) (cut p b) b s (frame p b ∘ dir) (view p b s ∘ dir) ≤
      ENNReal.ofReal (2*C) := by
  rw [endpointSum,Fin.sum_univ_two,two_mul,ENNReal.ofReal_add hC hC]
  exact add_le_add (h.fee hs hh (dir_abs 0)) (h.fee hs hh (dir_abs 1))

end Wide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper
end
