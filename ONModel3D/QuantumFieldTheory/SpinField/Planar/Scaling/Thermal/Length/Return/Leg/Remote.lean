module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Far.Formula
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Far.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Highest.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Check
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Triangular

/-! Comparison with the distant source recovers each coefficient by triangular inversion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg

open Collision Filter QFTInfra.Foundation
open FirstZero.Orbit (Cycle unitReading)
open Pole (tip sum total far_admits)
open scoped Topology

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {q : Cycle}

variable {Γ : Ring.Gauge}

theorem remote_compare_at (h : SelectedAt ν S z μ Γ q) {K : ℝ} (hK : 0 < K)
    {L : Filter (Point 2 × ℝ)} (hl : L ≤ outside q) (ha : ∀ᶠ a in L, Admissible Γ K a.1) (k : ℕ) :
    Tendsto (fun a : Point 2 × ℝ =>
      sum 0 (fun j => farAt q.main ν z Γ j a.1 a.2) (fun j => Leg.pureAt q.main ν z Γ j a.2) k -
        total 0 (unitReading μ) k * legAt q.main ν z Γ tip a.1) L (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨D,hD,hP⟩ := outer_check h
  let d := (1/D)^(k+1)
  have hd : 0 < d := pow_pos (div_pos zero_lt_one (zero_lt_one.trans_le hD)) _
  let M := max 1 |total 0 (unitReading μ) k|
  obtain ⟨t,ht,hT⟩ := Leg.compare_at (unit_tip_at h.toSampleAt) h.toSampleAt hK
    (by norm_num : (0:ℝ) < 1/4) (by norm_num) (by omega : 4 ≤ k+4)
    (le_max_left 1 _ : 1 ≤ M) (mul_pos hd (half_pos hε))
  obtain ⟨ρ,hρ,hr⟩ := hT 1 zero_lt_one
  have hv : ∀ᶠ v : Point 2 in 𝓝[≠] 0, 0 < ‖v‖ ∧ ‖v‖ ≤ ρ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hρ)]
      with v hv hv'
    exact ⟨norm_pos_iff.mpr hv,(dist_zero_right v).symm.trans_le (Metric.mem_ball.mp hv').le⟩
  filter_upwards [((outside_fst q).eventually hv).filter_mono hl,
    ((outside_snd q).eventually (far_source_at h k (le_max_right ..) ht)).filter_mono hl,
    ((outside_snd_atTop q).eventually (eventually_ge_atTop (2:ℝ))).filter_mono hl,
    ha,((outside_snd q).eventually hP).filter_mono hl] with a h₁ h₂ h₃ hv hp
  have he := hr (far_admits k le_rfl h₃) h₂ h₁.1 h₁.2 hv
  have hlo : d ≤ Pole.normalRatio Γ a.2 k :=
    pow_le_pow_left₀ (div_pos zero_lt_one (zero_lt_one.trans_le hD)).le hp.2.1 _
  rw [far_packet_at q.main h.toSeparatedBound Γ k a.1 hp.1, mul_assoc, ← mul_sub,
    abs_mul, abs_of_pos (hd.trans_le hlo)] at he
  rw [Real.dist_eq,sub_zero]
  exact (le_of_mul_le_mul_left
    ((mul_le_mul_of_nonneg_right hlo (abs_nonneg _)).trans he) hd).trans_lt (half_lt_self hε)

theorem far_compare_at (h : SelectedAt ν S z μ Γ q) {K : ℝ} (hK : 0 < K)
    {L : Filter (Point 2 × ℝ)} (hl : L ≤ outside q) (ha : ∀ᶠ a in L, Admissible Γ K a.1) (k : ℕ) :
    Tendsto (fun a : Point 2 × ℝ =>
      farAt q.main ν z Γ k a.1 a.2 - unitReading μ (k+1) * legAt q.main ν z Γ tip a.1)
      L (𝓝 0) := by
  refine Pole.triangular (L := L) (Δ := 0)
    (a := fun x j => farAt q.main ν z Γ j x.1 x.2)
    (c := fun x j => Leg.pureAt q.main ν z Γ j x.2) (g := fun x => legAt q.main ν z Γ tip x.1)
    h.toSnapshot.unit_zero (fun j => (tendsto_pure_at h j).comp ((outside_snd q).mono_left hl)) ?_
    (remote_compare_at h hK hl ha) k
  filter_upwards [((outside_fst q).mono_left hl).eventually self_mem_nhdsWithin] with x hx
  obtain ⟨h₀,h₁⟩ := leg_bound_at h.toSampleAt (unit_tip_at h.toSampleAt) (show x.1 ≠ 0 from hx)
  rwa [abs_of_nonneg h₀]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg
