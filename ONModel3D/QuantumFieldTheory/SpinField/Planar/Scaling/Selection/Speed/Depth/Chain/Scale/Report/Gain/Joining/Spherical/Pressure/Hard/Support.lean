module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Valid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Division
import Mathlib.Tactic.Linarith

/-! The initial real packet is a compatible odd singleton, supported
at the physical cell. The same holds for each recomputed packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Network Network.Flow MeasureTheory Filter
open Atlas (Cell embed embed_norm)
open QFTInfra.Foundation (Point)
open Spherical.Projection.Registration (Model)
open Mixed (Graph)
open Critical (Spacing)
open Letter.Period.Magnetic (N)
open Real (exp)
open scoped Classical ENNReal

variable {κ : Type} {F : Frame κ} (M : Model F)
    {r δ ε : ℝ} {f : SpinTest 2}

open Finset
open Atlas.Cell (child Digit)
variable {n b : ℕ}

open Pressure.Convolution (Carried)
open Spherical.Projection
open Disk
open Spherical.Projection.Registration

variable {M} {j : Cell n} {z : Atlas.Space}
    (d : Disk (1/(n:ℝ)) (Cell.center j)) (h : Admissible M (1/(n:ℝ)) δ)

local notation "σ" => (1/(n:ℝ))

theorem single_valid (hM : 5 ≤ M.radius) (hr : 0 < σ) (hu : 4*σ ≤ 1)
    (i : Fin 2) {x : Point 2} (hx : dist (embed x) j.center < 4*σ) :
    M.Valid Cell.center σ {j} (one M σ i x) := by
  refine valid (fun _ => tick_power M σ) ?_ ?_ ?_
  · intro k
    linarith only [tick_upper M hr,hu]
  · exact fun k l he => (he (Subsingleton.elim (α := Fin 1) k l)).elim
  intro k
  refine ⟨j,mem_singleton_self _,?_⟩
  linarith only [hx,tick_upper M hr,mul_le_mul_of_nonneg_right hM hr.le,hr]

theorem Disk.channel_support (hM : 5 ≤ M.radius) (f : SpinTest 2) (i : Fin 2) :
    Carried (fun g => M.Valid Cell.center σ {j} g ∧ Plain g.word ∧ g.word.1 = 1)
      (d.channel h f i) := by
  intro T ht
  rw [channel_eval]
  have hw (x : Point 2) : d.weightAt M δ f i x * T (one M σ i x) = 0 := by
    by_cases hx : d.w x = 0
    · simp only [weightAt,amount,hx,zero_mul]
    rw [ht _ ⟨single_valid hM h.pos h.upper i (d.near x hx),fun _ => rfl,rfl⟩,mul_zero]
  simp_rw [hw]
  exact MeasureTheory.integral_zero _ _

theorem Disk.packet_support (hM : 5 ≤ M.radius) (f : SpinTest 2) :
    Carried (fun g => M.Valid Cell.center σ {j} g ∧ Plain g.word ∧ g.word.1 = 1)
      (d.packet h f) := by
  intro T ht
  rw [packet_apply,map_sum,_root_.sum_apply]
  exact sum_eq_zero fun i _ => d.channel_support h hM f i T ht

theorem Disk.carried (hM : 5 ≤ M.radius) (f : SpinTest 2) :
    Carried (M.Valid Cell.center σ {j}) (d.packet h f) :=
  (d.packet_support h hM f).mono fun _ hg => hg.1

theorem Disk.odd (hM : 5 ≤ M.radius) (f : SpinTest 2) :
    Polarity.neg (d.packet h f) = -d.packet h f := by
  have hn : Convolution.Pulls (fun y : N Graph => -y) := by
    intro T
    exact ⟨-T,fun y => by
      change N.eval _ (-y) T = N.eval _ y (-T)
      rw [map_neg,map_neg]
      rfl⟩
  refine (d.packet_support h hM f).equal M σ Convolution.pull_neg hn ?_
  intro g hg
  rw [Polarity.neg_raw,Polarity.plain _ hg.2.1,hg.2.2,pow_one,neg_one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
