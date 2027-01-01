module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Endpoint.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trial.Powers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same schedule covers arbitrarily small separations above the inner cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Source.Expansion (affine vary)
open Source.Lattice (Window)
open Source.Insertion (cov drift driveTest coefficient)

variable {F : Frame} {w : Window} {f g k ω b W : Point 2 → ℝ} {x : Point 2}
    {J : Site → ℝ} {i : Fin 3} {a t u v : ℝ}

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
variable {C D p K L ε : ℝ}

open Equator.Quiet.Profile.Insertion (PositiveSource)
open Source.Expansion (Schedule Line)

namespace Endpoint

variable {B H M b l q r X p' : ℝ} {S : Schedule F.ν B} {z : Site}

open Moment.Trial (Run)
open Equator.Quiet.Profile.Insertion (Pricing Rate)
open Equator.Quiet.Profile.Price (Paid)

variable {ν : Construction.Mesh.Grid.Law} {j : Site} {d e V : ℝ}

variable {f' : Point 2 → ℝ} {mode : Mode} {flag : Bool}


open Moment.Trial (Length SourceData Budget schedule hole stage coupled source_zero regular)
open Equator.Quiet.Profile (Primitive Count)
open Equator.Quiet.Profile.Insertion (dyadicCost)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Variation (Power)

variable {G : Primitive.Control} {Y : Shell F.ν B G} {U R : ℝ}

theorem power (hr : Budget Y C H R) (hC : 1 ≤ C) (hB : 0 ≤ B) (hH : 0 ≤ H) (M : ℝ) :
    Power R 18 (cash (schedule Y hB hH (C*R^12) M)) := by
  have hm := Power.base hr.base (mul_nonneg hB Y.P.magnetic_pos.le)
    ((le_abs_self _).trans hr.point)
  exact ((hr.full (M := M) hC hB hH).add (hr.fee_cost hC hB hH)).add hm

theorem actual_line (h : Packet F Y w M a q p C l)
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hf : SourceData f g B H) (hs : Length F w ω M p X)
    (hz : w.a ≤ ‖F.position z‖) (hz' : ‖F.position z‖ ≤ 4*w.L) (hc : ‖F.position z‖ ≤ X) :
    Line F (schedule Y hB hH (C*X^12) (F.mass f)) a l q (G.c*M) (hole F Y z)
      w.u w.v z f 0 ω := by
  obtain ⟨L,hw,_⟩ := h.common
  obtain ⟨hu,hv,hb,hsmall,hd⟩ := stage h hz
  have hh : Y.σ ≤ 1/8 := by linarith only [Y.reserve,Y.small.2]
  have h₀ (t : ℝ) : affine f 0 t = f := by simp [affine]
  have hr := regular hf hH (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩) hh hb
  rw [affine,zero_smul,add_zero] at hr

  have hf₀ := source_zero hf
  refine ⟨⟨Y.P.free,hw.ready.smooth,hf₀.toCompactSource,
    ⟨MeasureTheory.integrable_zero _ _ _,HasCompactSupport.zero⟩,
    fun t _ => by rw [h₀]; exact hf₀,fun t _ => by rw [h₀]; exact le_rfl⟩,
    h.slice,hw.ready,hw.slow,h.smooth,hu,hv,hsmall,hd,?_,?_,?_⟩
  · intro j hj
    have hj' : ‖F.position j‖ ≤ ‖F.position z‖ := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl|rfl
      · rw [Frame.position_zero,norm_zero]
        exact norm_nonneg _
      exact le_rfl
    obtain ⟨h₁,h₂⟩ := hs.bounds j (hj'.trans hz') (hj'.trans hc)
    change |F.correction 1 j ω/a| ≤ C*X^12
    rw [abs_div,abs_of_pos h.slice.size,div_le_iff₀ h.slice.size]
    exact (hw.count _ h₁).trans ((mul_le_mul_of_nonneg_left h₂
      (mul_nonneg (zero_le_one.trans h.budget) h.slice.size.le)).trans_eq (by ring))
  · intro t _
    rw [h₀]
    exact coupled h hz hf₀
  intro t _ j _
  rw [h₀]
  exact hr j

end Endpoint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
