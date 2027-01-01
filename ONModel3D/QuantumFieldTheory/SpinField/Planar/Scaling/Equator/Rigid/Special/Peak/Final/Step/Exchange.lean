module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Step.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Step.Interpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The integrated physical identity supplies the exact chart
motion used by the correction. Both endpoint readings are
evaluated with the same lattice marks as before. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Peak Peak.Curvature Peak.Exchange
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

namespace Scene

variable {s : Scene hν hS hp} {z : Sample} {r : Rates} {δ C₀ γ : ℝ}
    {f : ℝ → ℝ → ℕ → ℝ → ℝ}

theorem Late.deep (s : Scene hν hS hp) (m : ℝ) :
    s.Late (fun z => m ≤ s.depth z.L z.R z.j) := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((tendsto_rpow_atTop
    (add_pos s.initial.A.power s.initial.A.power)).eventually_ge_atTop m)
  refine (Late.depth s (max T (max m 0))).mono fun z _ h => ?_
  obtain ⟨h₀,h₁,h₂⟩ := show T ≤ z.depth ∧ m ≤ z.depth ∧ 0 ≤ z.depth from by
    simpa only [max_le_iff] using h
  have hl := le_min_iff.mp (le_min_iff.mp h₁).2
  have hp := (le_min_iff.mp (le_min_iff.mp h₂).2).1
  have hj := h₀.trans ((min_le_left ..).trans (sub_nonneg.mp hp))
  exact le_min (hT _ hj) (le_min hl.1
    (hl.2.trans (sub_le_sub_left (Nat.cast_le.mpr (Nat.le_succ z.j)) _)))

def Integrated (s : Scene hν hS hp) (r : Rates) (γ C : ℝ)
    (f : ℝ → ℝ → ℕ → ℝ → ℝ) :=
  s.Late fun z => ∃ P Q, Step.Balance (γ*s.depth z.L z.R z.j) C
    (f z.L z.R z.j) (f z.L z.R (z.j+1)) (s.diff r z.L z.R z.j) P Q

set_option maxHeartbeats 800000 in
theorem exchange (hd : δ ≤ 1) (hr : s.Room r δ C₀)
    {C D : ℝ} (hγ : 0 < γ) (hf : s.Fixed f) (hc : s.Covered γ C f)
    (hi : s.Integrated r γ D f) : s.ExchangeLaw r γ := by
  obtain ⟨A,hβ,he,ha⟩ := chart hγ hf hc
  have h₁ : s.Late (fun z => Endpoint C (γ*s.depth z.L z.R (z.j+1)) (f z.L z.R (z.j+1))) :=
    Late.advance hc
  refine ⟨A,hβ,he,max C D,show s.Late (s.ExchangeAt r A (max C D)) from ?_⟩
  refine ((Late.depth s s.threshold).and ((Late.deep s 2).and (h₁.and hi))).mono ?_
  rintro z hz ⟨hn,hm,hk,P,Q,hb⟩
  have hj := diff_joint hd hr hz hn (γ*s.depth z.L z.R z.j)
  obtain ⟨H,V,hv,h₀,h₂⟩ := Step.equation hb hj
  have hh : γ*s.depth z.L z.R z.j ≤ 2*(γ*s.depth z.L z.R (z.j+1)) := by
    exact (div_le_iff₀' two_pos).mp (Exchange.next_window s.initial.A.power hγ hm)
  have hh' := Equator.Quiet.Profile.controlled_shrink hk.bounded hh
    (show 2 ≤ exp (γ*s.depth z.L z.R z.j) by linarith only [hb.deep])
  unfold ExchangeAt
  rw [he,ha]
  refine ⟨H,V,P,Q,raise_price hv (le_max_right ..),h₀,?_,hk.reduce.2,?_⟩
  · rw [h₂]
    exact controlled_mono hh' (le_max_left ..)
  intro a _
  rw [h₂,sub_self,abs_zero]
  exact mul_nonneg (hb.constant.trans (le_max_right ..)) (exp_pos _).le

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
