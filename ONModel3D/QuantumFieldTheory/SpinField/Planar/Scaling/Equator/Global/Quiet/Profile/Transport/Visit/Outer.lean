module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Visit.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Outer.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Calibration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On the growing outer wall the primitive uses a power controlled by the
sample rate. This price is allowed one copy of the test domain factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Visit

open Filter Real Set
open Critical NonGaussian MeasureTheory Stress.Fixed
open Peak Peak.Curvature
open Rigid.Special.Final (Scene Rates)
open Selection.Speed (spacing)
open Selection.Observation.Estimate.Discrete (Raw vector)
open Insertion (Frame Entries)
open Frame (Shell)
open Growth (Scales Record Layout Station Reserve)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {x : Scene hν hS hp} {z : ℕ → Sample} {s : Scales}
    {B K J C L A α : ℝ} {i : ℕ}


namespace Track

variable (h : Track x z s)
include h

theorem cost :
    ∀ᶠ i in atTop, x.initial.g.cost*amount x z i*(s.window i/64)^(z i).ν ≤
      x.initial.g.cost*(x.sampleTest.B+2)*s.size i := by
  have hw := s.w_pos
  have he := s.positive
  filter_upwards [h.amount_le,h.slow.eventually_le_const (div_pos he hw),
    s.large.eventually_ge_atTop 0] with i hi hv hm
  have hc := x.initial.g.cost_pos
  have hb := hi.1.trans hi.2
  have hl := s.window_rate.positive i
  refine mul_le_mul (mul_le_mul_of_nonneg_left hi.2 hc.le) ?_ (by positivity) (by positivity)
  refine (rpow_le_rpow (by positivity : 0 ≤ s.window i/64)
    (div_le_self hl.le (by norm_num)) (h.valid i).1.1.le).trans ?_
  rw [Scales.window,Scales.size,← exp_mul,exp_le_exp]
  have ht : (z i).ν*s.w ≤ s.e := (le_div_iff₀ hw).mp hv
  linarith only [mul_le_mul_of_nonneg_right ht hm]

set_option maxHeartbeats 900000 in
theorem outer :
    ∃ T : ℝ, ∀ᶠ i in atTop, CubicTensor (tensorAt x z i) ∧
      Outer (current x z s i) (s.window i) (T*s.size i)
        (Count.corrected (spacing (time z i)) (tensorAt x z i) (scalarAt x z i)) := by
  have hs : x.sampleTest.β + x.sampleTest.β < x.R.ξ := x.initial.space
  have hw : 16*s.w ≤ x.initial.g.c := by linarith only [h.small,s.mesh,s.w_pos]
  have hA := (zero_lt_one.trans x.R.fast).le
  obtain ⟨K,hK,hk⟩ := Frame.Visit.windows (g := x.initial.g) hν
    x.R.hk x.R.params hA x.R.reading.table x.R.window
  refine ⟨64^3*K+64^3*(x.initial.g.cost*(x.sampleTest.B+2)),?_⟩
  have hv := Frame.Visit.span hs h.valid h.depth s.w_pos hw
  have hp := x.initial.family.eventually_sample inter_subset_right (E := x.sampleTest)
    rfl h.valid h.depth h.slow
  filter_upwards [hv,hp,h.late.eventually hk,h.late.eventually
    (Peak.Wall.trajectory_local hν x.R.hk x.R.D x.R.params hA),
    h.cost,s.size_top.eventually_ge_atTop 1] with i h₁ h₂ h₃ h₄ h₅ h₆
  rw [← h.step i] at h₁ h₂
  obtain ⟨_,hL,ht⟩ := h₃ h₁
  obtain ⟨n,J,hU,_⟩ := h₄
  have hl : s.window i/64 ∈ Icc (exp (-(x.initial.g.c*s.deep i))) (exp (x.initial.g.c*s.deep i)) := by
    have hm := h₁.positive
    have hr := h₁.room
    have hy : 64 ≤ s.window i := h₁.large
    refine ⟨(exp_le_one_iff.mpr (by linarith only [hm,hr])).trans ?_,
      (div_le_self (s.window_rate.positive i).le (by norm_num)).trans
        (exp_le_exp.mpr (by linarith only [hm,hr]))⟩
    exact (one_le_div (by norm_num)).mpr hy
  obtain ⟨he,hh⟩ := Frame.outer_entries (F := current x z s i) (L := s.window i)
    hν hU hL h₁.large ht h₂ hl (h.valid i).1.1.le h₅
  refine ⟨hU.cubic,⟨he.scalar,he.support,fun j k => (he.price j k).trans ?_⟩,hh⟩
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right (by positivity) h₆) (le_of_eq (by ring))

end Track

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Visit
end
