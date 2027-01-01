module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Counter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Run
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Compare the two stress tensors using the same integer prediction wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open Selection.Observation.Estimate.Discrete (Raw tensor vector vector_sub)
open WallFilter (grad_sub)
open WallFilter.Lattice (pair_sub)
open Equator.Quiet.Profile.Insertion (Entries Edge)
variable {U V : Raw} {M K H : ℝ}

open Peak.Wall (terminal)
open Selection.Observation.Estimate.Discrete.Change.Coarse (trajectory)
open Stress.Fixed.Construction.Mesh
open WallFilter.Linear
open scoped Topology
variable {ν : Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

theorem common_wall (t : ℝ) (hu : 0 < u) :
    Count.inner (exp t) u = Transport.inner (terminal (log (4*u)+t)) := by
  rw [← Transport.terminal_inner,terminal,Count.inner,exp_sub,exp_add,
    exp_log (by positivity),exp_log (by norm_num)]
  congr 1
  ring

theorem common_entries {W : Raw} {n : ℕ}
    (hf : WallFilter.Linear.Entries n (W-U) M)
    (hg : WallFilter.Linear.Entries n (W-V) K) :
    WallFilter.Linear.Entries n (U-V) (K+M) := by
  rw [show U-V = (W-V) - (W-U) by abel]
  refine ⟨fun i j => (hg.bounded i j).sub (hf.bounded i j),
    fun i j σ τ h => congrArg₂ (· - ·) (hg.support i j h) (hf.support i j h),?_⟩
  intro i j
  refine (mul_le_mul_of_nonneg_left (Selection.Observation.Estimate.Discrete.Change.predict_sub
    (hg.bounded i j) (hf.bounded i j) n) (by positivity : 0 ≤ (n:ℝ)^3)).trans ?_
  rw [mul_add]
  exact add_le_add (hg.price i j) (hf.price i j)

variable (S₀ : Scene hν hS hp)

set_option maxHeartbeats 900000 in
theorem differences :
    ∀ᶠ t : ℝ in atTop, ∀ s : ℝ, |s-t| ≤ t^S₀.R.ξ/2 →
      WallFilter.Linear.Entries (Transport.inner (terminal s)) (S₀.R.V s - S₀.R.V t)
        (exp (-(t^S₀.R.ξ))) := by
  have h := S₀.R.reading.table
  have h₀ := (zero_lt_one.trans S₀.R.fast).le
  have hI : Selection.Observation.Estimate.Discrete.Change.Interval S₀.R.V S₀.R.α S₀.R.κ S₀.R.ξ :=
    Selection.Observation.Estimate.Discrete.Change.Uniform.interval
      (W := Grid.Window.standard S₀.R.k S₀.R.hk) (Y := Grid.heights S₀.R.k S₀.R.D)
      hν S₀.R.hk h₀ S₀.R.params h.power h.unit h.room S₀.R.uniform (S₀.R.root.fixed S₀.R.params)
  have hb := WallFilter.tensor_local hν S₀.R.hk S₀.R.D S₀.R.params h₀ h.power h.room
  simpa only [rpow_one,div_one,Selection.Speed.error] using
    Transport.short_difference S₀.R.params h.power h.unit h.room hI hb 1 one_pos one_pos

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
