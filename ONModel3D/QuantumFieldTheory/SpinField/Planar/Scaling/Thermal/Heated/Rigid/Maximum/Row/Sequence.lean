module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Row.Definition

/-! The primary records meet both local regularity conditions, including every coordinate flip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Run

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open scoped Topology

variable {β C B N D δ ε : ℝ} {μ : Collision.State} {a b x y z : Site}
    {r T n J k : ℕ} {l : Observable → ℝ}

open Rigid.Local (Flip)
open Rigid.Local.Flip (act zero zero_act)
variable {ν : Collision.State} {L : ℕ}

variable (s : Run ν)

def reindex {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) : Run ν where
  n := s.n ∘ k
  L := s.L ∘ k
  J := s.J ∘ k
  late := s.late.comp hk
  d i := s.d (k i)

def R (i : ℕ) := (s.d i).R

def ratio (i : ℕ) := (s.R i:ℝ) / s.n i

theorem late_n : Tendsto s.n atTop atTop :=
  tendsto_atTop_mono (fun i => (s.d i).starts) s.late

theorem late_R : Tendsto s.R atTop atTop :=
  tendsto_atTop_mono (fun i => (s.d i).peak.low) s.late_n

theorem small : Tendsto (fun i => (s.J i:ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp s.late)

def seq : Local.Sequence ν where
  n := s.n
  a i := (s.d i).a
  b i := (s.d i).b
  N i := (s.d i).N
  pos i := (s.d i).pos
  late := s.late_n
  norm i := (s.d i).peak.positive

theorem bounds : s.seq.Bounds := by
  refine ⟨?_,fun i => (s.d i).peak.pos,?_,?_,?_⟩
  · exact squeeze_zero (fun i => mul_nonneg (Nat.cast_nonneg _)
      (m_nonneg (Length.in_band (s.d i).peak.row.band))) (fun i => (s.d i).mass_small) s.small
  · intro k _
    filter_upwards [s.late.eventually_ge_atTop k] with i hi
    exact (s.d i).reader ((s.d i).within hi)
  · intro k hk
    have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
    refine ⟨(2*(k:ℝ))^(95/32:ℝ),by positivity,?_⟩
    filter_upwards [s.late.eventually_ge_atTop k] with i hi
    exact (s.d i).power hk hi
  intro k _ ε hε
  filter_upwards [s.late.eventually_ge_atTop k,s.small.eventually_le_const hε] with i hi hj z hz j
  exact ((s.d i).bond z (Cut.box_subset ((s.d i).within hi) hz) j).trans
    (mul_le_mul_of_nonneg_right hj (Unit.p_nonneg ..))

theorem turn : Local.Turn s.seq := by
  constructor
  · intro k _
    filter_upwards [s.late.eventually_ge_atTop k] with i hi
    have hx := Cut.box_subset ((s.d i).within hi)
    exact ⟨fun h => (s.d i).far.1 (hx h),fun h => (s.d i).far.2 (hx h)⟩
  intro k hk
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  refine ⟨(2*(k:ℝ))^(95/32:ℝ),by positivity,?_⟩
  filter_upwards [s.late.eventually_ge_atTop k] with i hi g
  exact (s.d i).turned hk hi g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Run
end
