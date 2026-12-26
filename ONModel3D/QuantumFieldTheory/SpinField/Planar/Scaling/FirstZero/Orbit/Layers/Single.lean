module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Mean
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Site
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Fixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Highest.Filter

/-! Compare the reflected leg and the reference at the same site,
then average over the returning radii on the shared stage. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers

open Collision Filter
open Cloud (Stage atom)
open Replica.Free (Dose)
open Lower (single single_sum image image_apply short shortAt ref ref_sum mix mixAt sum_mix_at mean)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
  {Δ : ℝ} {Γ : Ring.Gauge} {q : Cycle}

section

variable (h : SelectedAt ν S z μ Γ q) {c : ℝ} (hp : 0 < c)

include h hp

theorem single_ref_at :
    Tendsto (fun p => single ν z c p.2 (shortAt Γ p.1 p.2) -
      Γ.kernel 0 (image c) * ref ν z p.2 (shortAt Γ p.1 p.2)) q.phase (𝓝 0) := by
  let g := Γ.kernel 0 (image c)
  let F (a : Stage) (v : Dose) := single ν z c a v - g * ref ν z a v
  have hl (a v) : F a v = Cloud.sum v (fun i => F a (atom i)) := by
    unfold F
    rw [single_sum, ref_sum, Cloud.sum_sub_fun, Cloud.sum_const_mul]
  have hi : image c ≠ 0 := by
    intro e
    have ht := congrFun e 0
    rw [image_apply, Pi.zero_apply] at ht
    linarith only [ht,hp]
  obtain ⟨K,hK,hc⟩ := covers h
  have ht := Leg.one_at h.toSampleAt hK hi
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he := Metric.tendsto_nhds.mp ht _ (half_pos hε)
  simp only [Real.dist_eq, sub_zero] at he ⊢
  refine eventually_curry_iff.mpr ?_
  have hx := (Pole.inward_coord zero_lt_one).and (Pole.inward_coord (mul_pos zero_lt_two hp))
  have hall := zone_small_at hc ((hx.filter_mono inf_le_left).and (he.filter_mono inf_le_right))
  filter_upwards [q.radial_pos,hall] with r hr hr'
  have hb := short_le_at q.main (Γ := Γ) (F := F) (M := ε/2) hr hl (by
    intro x hxr i hi
    obtain ⟨⟨⟨hx₀,hx₁⟩,_,hx₂⟩,hs⟩ := hr' x hxr
    have hd := (single_atom_at h.toSampleAt hi hx₀ hx₂).sub
      ((ref_atom_at h.toSampleAt hi hx₀ hx₁).const_mul g)
    filter_upwards [hd.abs.eventually_lt_const hs] with a ha
    unfold F
    rw [sub_div, mul_div_assoc]
    exact ha.le)
  exact hb.mono fun _ ha => ha.trans_lt (half_lt_self hε)

theorem single_limit_at :
    Tendsto (fun p => single ν z c p.2 (shortAt Γ p.1 p.2)) q.phase
      (𝓝 (Γ.kernel 0 (image c) * q.slopeAt ν z Γ)) := by
  have ht := (single_ref_at h hp).add
    ((ref_limit_at h).const_mul (Γ.kernel 0 (image c)))
  simpa only [zero_add, sub_add_cancel] using ht

theorem single_mix_at :
    Tendsto (fun p => single ν z c p.2 (mixAt Γ p.1 p.2)) q.spread
      (𝓝 (Γ.kernel 0 (image c) * q.slopeAt ν z Γ)) := by
  refine (q.mean_limit (F := fun r a => single ν z c a (shortAt Γ r a))
    (single_limit_at h hp)).congr fun p => ?_
  rw [single_sum ν z c p.2 (mixAt Γ p.1 p.2), sum_mix_at]
  exact congrArg (mean p.1) (funext fun r => single_sum ν z c p.2 (shortAt Γ r p.2))

end

variable (h : Selected ν S z μ Δ q) {c : ℝ} (hp : 0 < c)

include h hp

theorem single_ref :
    Tendsto (fun p => single ν z c p.2 (short Δ p.1 p.2) -
      powerKernel Δ 0 (image c) * ref ν z p.2 (short Δ p.1 p.2)) q.phase (𝓝 0) := by
  simpa only [show shortAt (Ring.homogeneous Δ) = short Δ from rfl,
    show (Ring.homogeneous Δ).kernel = powerKernel Δ from rfl] using single_ref_at h.general hp

theorem single_limit :
    Tendsto (fun p => single ν z c p.2 (short Δ p.1 p.2)) q.phase
      (𝓝 (powerKernel Δ 0 (image c) * q.slope ν z Δ)) := by
  simpa only [slope_power, show shortAt (Ring.homogeneous Δ) = short Δ from rfl,
    show (Ring.homogeneous Δ).kernel = powerKernel Δ from rfl] using single_limit_at h.general hp

theorem single_mix :
    Tendsto (fun p => single ν z c p.2 (mix Δ p.1 p.2)) q.spread
      (𝓝 (powerKernel Δ 0 (image c) * q.slope ν z Δ)) := by
  simpa only [slope_power, show mixAt (Ring.homogeneous Δ) = mix Δ from rfl,
    show (Ring.homogeneous Δ).kernel = powerKernel Δ from rfl] using single_mix_at h.general hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers
