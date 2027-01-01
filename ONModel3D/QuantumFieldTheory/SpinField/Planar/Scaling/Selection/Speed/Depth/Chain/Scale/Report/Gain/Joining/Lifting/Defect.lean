module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Kernel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The defect has zero limiting coordinate. Its high-moment
estimate now follows from the local kernel estimate. -/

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

theorem Crude.seed_slim (h : f.Crude k c C e) (z : F) :
    Slim x.strict k c (C*‖z‖) (f.seed z) := by
  simpa only [pow_zero,one_apply_eq_self,Nat.cast_zero,mul_zero,Real.exp_zero,mul_one]
    using h 0 z

def defectCost (C e : ℝ) := C*exp e+C*C

theorem defectCost_pos (e : ℝ) (hC : 0 < C) : 0 < defectCost C e := by
  unfold defectCost
  positivity

theorem Crude.defect_slim (h : f.Crude k c C e) (hk : 1 ≤ k)
    (hC : 0 ≤ C) (hf : ∀ z, ‖f.shift z‖ ≤ C*‖z‖) (z : F) :
    Slim x.strict k c (defectCost C e*‖z‖) (f.defect z) := by
  have hu := h 1 z
  rw [pow_one,Nat.cast_one,mul_one] at hu
  have hv := (h.seed_slim (f.shift z)).mono le_rfl
    (mul_le_mul_of_nonneg_left (hf z) hC)
  rw [defect,sub_eq_add_neg]
  exact (hu.add hk (hv.neg hk)).mono le_rfl (le_of_eq (by unfold defectCost; ring))

namespace Coordinates

variable {w : f.Coordinates a N C}

/-- In the coordinate identity it suffices to read one push of each
seed. This is a limit of finite words at a fixed parameter. -/
def Updates (w : f.Coordinates a N C) : Prop :=
  ∀ z, Tendsto (w.observe (x.step (f.seed z))) atTop (𝓝 (f.shift z))

omit [Nonempty A] in
theorem observe_seed (w : f.Coordinates a N C) (z : F) :
    Tendsto (w.observe (f.seed z)) atTop (𝓝 z) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with i hi
  rw [observe,w.support z i hi,w.same hi (w.support z),w.right]

theorem Updates.zero (h : w.Updates) (z : F) :
    Tendsto (w.observe (f.defect z)) atTop (𝓝 0) := by
  have ht := (h z).sub (w.observe_seed (f.shift z))
  rw [sub_self] at ht
  exact ht.congr fun i => by simp only [observe,defect,map_sub]

variable {L : ℕ}

theorem decay (hk : 2 ≤ k) (hc : 0 < c) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hE : Envelope a c H) (hL : Spectrum.Cut m (a+a) d (polynomial N a C) (c/2) P L)
    (hf : ∀ z, ‖f.shift z‖ ≤ C*‖z‖) (hu : w.Updates) (hs : f.Crude (4*k) c C e)
    (h : w.Kernel k d) (hR : P*reserve C H*defectCost C e ≤ R) :
    f.Decay k (d/2) R := by
  intro n z
  have ha : Admitted x (f.defect z) := (w.admitted z).step.sub (w.admitted _)
  refine (h.extend hk hc hC hH hE hL (fun w => (hs.seed_slim w).whole) ha
    (hs.defect_slim (by omega) hC hf z) (hu.zero z) n).mono ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hR (Real.exp_pos _).le) (norm_nonneg z))
  ring

end Coordinates

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting
end
