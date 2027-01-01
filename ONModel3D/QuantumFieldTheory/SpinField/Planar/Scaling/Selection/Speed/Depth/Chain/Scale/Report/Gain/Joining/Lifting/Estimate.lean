module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Defect

/-! Put the crude, corrected and defect estimates on a shared
budget fixed before the law is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting

open Finset Filter MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Tier (Slim Symmetric Respects lo)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m n r k j a i t : ℕ} {p : Letters A} {β : Group3 →* Equiv.Perm A}
    {K : Channel (width m) A} {V W X Y Z : Hilbert p} {d D c C b B e E : ℝ}


open Spectrum (Base Band Admitted Damping)
variable {x : Base β K p} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α P R H : ℝ} {z : F}

open Meet.Reading.Orbit.Moment (two_le)

namespace Frame

variable {f : Frame x F} {N : ℕ}

/-- Only the two high-band estimates concern arbitrary cylinders.
The intertwining and the crude spatial estimates use the fixed columns. -/
structure Data (f : Frame x F) (k a N : ℕ) (c C d e : ℝ) where
  coordinate : f.Coordinates a N C
  dynamics : coordinate.Updates
  inverse : f.Inverse (d/2) C
  advance : ∀ z, ‖f.shift z‖ ≤ C*‖z‖
  crude : f.Crude (4*k) c C e
  high_two : coordinate.Kernel 2 d
  high : coordinate.Kernel k d

variable {L : ℕ}

theorem Data.estimate (h : f.Data k a N c C d e)
    (hk : 2 ≤ k) (hd : 0 < d) (hc : 0 < c) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hE : Envelope a c H) (hL : Spectrum.Cut m (a+a) d (polynomial N a C) (c/2) P L)
    (h₀ : C ≤ R) (h₁ : polynomial N a C ≤ R) (h₂ : P*reserve C H*defectCost C e ≤ R) :
    f.Estimate k (a+a) c R (d/2) e := by
  have ht := Coordinates.decay hk hc hC hH hE hL h.advance h.dynamics h.crude h.high h₂
  refine ⟨fun n z => ?_,fun n z => ?_,ht,fun n z => ?_,?_,?_⟩
  · exact (h.inverse n z).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₀ (Real.exp_pos _).le) (norm_nonneg _))
  · exact (slim_lower (h.crude n z) (by omega) (by omega : k ≤ 4*k)).mono le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ (Real.exp_pos _).le)
        (norm_nonneg _))
  · exact lp_exponent hk (ht n z)
  · exact h.high.correct hk hC (fun z => (h.crude.seed_slim z).whole) h₀ h₁ hd
  · exact h.high_two.correct le_rfl hC
      (fun z => lp_exponent (by omega) (h.crude.seed_slim z).whole) h₀ h₁ hd

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting
end
