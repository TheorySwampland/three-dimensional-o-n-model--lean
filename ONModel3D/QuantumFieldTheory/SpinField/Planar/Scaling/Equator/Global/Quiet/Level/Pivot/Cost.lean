module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Action
import UniqueCFT.Entropy.Pulse.Transport
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A band at a fixed position costs the same after every axial
turn. Repeating the estimate on disjoint time intervals therefore
charges just a fraction of the total motion, plus the tip bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Set MeasureTheory
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {T l d : ℝ} {a b : ℝ≥0∞}
    {L R Y : Set ℂ} {P : ℝ → VonNeumannAlgebra H} {Z : VonNeumannAlgebra H}

local notation "𝓜" => planeNet G.net

theorem swing_charge (hr : Corner.Rotations G ξ) (hx : ‖ξ T‖ = 1)
    (hl : IsOpen L) (hR : IsOpen R) (hy : IsOpen Y)
    (hb : Bornology.IsBounded R) (hb' : Bornology.IsBounded Y) (he : L ⊆ R) (t : ℝ) :
    chargeAt (ξ T) (𝓜 (swing L t)) (𝓜 (swing R t)) (𝓜 (swing Y t)) =
      chargeAt (ξ T) (𝓜 L) (𝓜 R) (𝓜 Y) := by
  obtain ⟨u,-,hs,hu⟩ := Biarc.axial_action hr (Circle.exp t)
  have hi (D : Set ℂ) (ho : IsOpen D) (h : Bornology.IsBounded D) :=
    (hu _ ho h).trans (congrArg 𝓜 (spin_image t D))
  unfold swing
  rw [← chargeAt_fixed u hx (hs T) (𝓜 L) (𝓜 R) (𝓜 Y),hi _ hl (hb.subset he),
    hi _ hR hb,hi _ hy hb']

theorem repeat_increment (v : Vacuum x) (hd : 0 < d) (hl : d ≤ l/4)
    (hm : MonotoneOn P (Icc 0 l)) (hz : Apart (P l) Z) (hs : Approximable Z)
    (h : ∀ t ∈ Icc d (l-d), a ≤ chargeAt x (P (t-d)) (P (t+d)) Z + b) :
    a ≤ ENNReal.ofReal (4*d/l) * chargeAt x (P 0) (P l) Z + b := by
  have hi (u : ℝ) (hu : u ∈ Icc 0 (l-2*d)) :
      a-b ≤ chargeAt x (P u) (P (u+2*d)) Z := by
    have he := h (u+d) ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
    rwa [add_sub_cancel_right,add_assoc,← two_mul,← tsub_le_iff_right] at he
  have he := Tip.pack_time (μ := Measure.dirac (0:ℝ)) (S := Set.univ) (T := Set.univ)
    (U := fun _ => id) (A := fun _ => P) (Y := fun _ => Z)
    (f := fun _ => a-b) (c := 1) v MeasurableSet.univ (show 0 < 2*d by linarith only [hd])
      (show 2*d ≤ l/2 by linarith only [hl]) (fun _ _ => continuousOn_id)
      (fun _ _ => by simp) (fun _ _ => ⟨hm,hz,hs,hi⟩)
  rw [← tsub_le_iff_right]
  simpa only [Measure.restrict_univ,lintegral_dirac,one_mul,show 2*(2*d) = 4*d by ring] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
