module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Fixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Highest.Filter

/-! A fixed reference leg normalizes both the shell and its finite average. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers

open Collision Filter
open FirstZero.Orbit (Cycle)
open Cloud (Stage atom)
open Replica.Free (Dose)
open Collision.Lower (single single_sum image image_apply shortAt ref ref_sum mixAt sum_mix_at mean)
open scoped Topology

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
  {Γ : Ring.Gauge} {q : Cycle}

section

variable (h : SelectedAt ν S z μ Γ q) {c : ℝ} (hp : 0 < c)

include h hp

theorem single_ref_at :
    Tendsto (fun p => single (ν p.2.2) z c p.2 (shortAt Γ p.1 p.2) -
      Γ.kernel 0 (image c) * ref (ν p.2.2) z p.2 (shortAt Γ p.1 p.2)) q.phase (𝓝 0) := by
  let g := Γ.kernel 0 (image c)
  let F (a : Stage) (v : Dose) := single (ν a.2) z c a v - g * ref (ν a.2) z a v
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
    Tendsto (fun p => single (ν p.2.2) z c p.2 (shortAt Γ p.1 p.2)) q.phase
      (𝓝 (Γ.kernel 0 (image c) * slopeAt q ν z Γ)) := by
  have ht := (single_ref_at h hp).add
    ((ref_limit_at h).const_mul (Γ.kernel 0 (image c)))
  simpa only [zero_add, sub_add_cancel] using ht

theorem single_mix_at :
    Tendsto (fun p => single (ν p.2.2) z c p.2 (mixAt Γ p.1 p.2)) q.spread
      (𝓝 (Γ.kernel 0 (image c) * slopeAt q ν z Γ)) := by
  refine (q.mean_limit (F := fun r a => single (ν a.2) z c a (shortAt Γ r a))
    (single_limit_at h hp)).congr fun p => ?_
  rw [single_sum (ν p.2.2) z c p.2 (mixAt Γ p.1 p.2), sum_mix_at]
  exact congrArg (mean p.1) (funext fun r => single_sum (ν p.2.2) z c p.2 (shortAt Γ r p.2))

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers
