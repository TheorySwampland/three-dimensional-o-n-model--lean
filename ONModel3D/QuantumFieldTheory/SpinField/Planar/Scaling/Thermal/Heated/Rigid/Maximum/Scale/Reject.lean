module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Scale.Infrared

/-! Separate the two possible behaviors of the ratio of observation and thermal widths. -/

public section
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
    {R r T n J k : ℕ} {l : Observable → ℝ}

open Rigid.Local (Flip)
open Rigid.Local.Flip (act zero zero_act)
variable {ν : Collision.State} {L : ℕ}

variable (s : Run ν)

theorem reject {S : LatticeFamily} (hv : Local.Result ν)
    (hs : ∀ p : Run ν, p.Visible)
    (he : Tendsto s.ratio atTop atTop →
      ∃ (f : ℕ → ℕ) (hf : Tendsto f atTop atTop), (s.reindex hf).Realized S) : False := by
  have ht : Tendsto s.ratio atTop atTop := by
    refine tendsto_atTop.mpr fun A => ?_
    by_contra h
    obtain ⟨f,hf,hf'⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
    obtain ⟨k,hk⟩ := exists_nat_gt (max A 1)
    have hk' : 1 ≤ k := by exact_mod_cast (le_max_right A 1).trans hk.le
    let p := s.reindex hf.tendsto_atTop
    refine p.finite hv (hs p) hk' fun i => ?_
    have hq : (p.R i:ℝ)/p.n i ≤ k :=
      (lt_of_not_ge (hf' i)).le.trans ((le_max_left A 1).trans hk.le)
    exact_mod_cast (div_le_iff₀ (Nat.cast_pos.mpr (p.d i).pos)).mp hq
  obtain ⟨f,hf,h⟩ := he ht
  exact (s.reindex hf).infrared h (ht.comp hf) (hs _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Run
