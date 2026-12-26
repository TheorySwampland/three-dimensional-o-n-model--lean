module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Mean
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Site
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Fixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Highest.Filter

/-! Compare the mirrored endpoint to the fixed reference leg at the
same sampled site. The difference goes to zero uniformly over shrinking
windows before passing to the finite average over radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

open Filter
open Cloud (Stage atom)
open Replica.Free (Dose)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {b : ℕ → ℝ}
  (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
  (hu : UnitCovariance μ Δ) (hc : CollisionLaw μ Δ b) {c : ℝ} (hp : 0 < c)

include h hg hu hc hp

theorem single_ref :
    Tendsto (fun p => single ν z c p.2 (short Δ p.1 p.2) -
      powerKernel Δ 0 (image c) * ref ν z p.2 (short Δ p.1 p.2)) phase (𝓝 0) := by
  let g := powerKernel Δ 0 (image c)
  let F (a : Stage) (v : Dose) := single ν z c a v - g * ref ν z a v
  have hl (a v) : F a v = Cloud.sum v (fun i => F a (atom i)) := by
    unfold F
    rw [single_sum, ref_sum, Cloud.sum_sub_fun, Cloud.sum_const_mul]
  have hi : image c ≠ 0 := by
    intro e
    have ht := congrFun e 0
    rw [image_apply, Pi.zero_apply] at ht
    linarith only [ht,hp]
  have ht := (Pole.one h hg hu hc hi).mono_left Pole.inward_le
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he := Metric.tendsto_nhds.mp ht _ (half_pos hε)
  simp only [Real.dist_eq, sub_zero] at he ⊢
  refine eventually_curry_iff.mpr ?_
  have hx := (Pole.inward_coord zero_lt_one).and (Pole.inward_coord (mul_pos zero_lt_two hp))
  filter_upwards [radial_pos, zone_small (Δ := Δ) (hx.and he)] with r hr hall
  have hb := short_le (Δ := Δ) (F := F) (M := ε/2) hr hl (by
    intro x hxr i hi
    obtain ⟨⟨⟨hx₀,hx₁⟩,_,hx₂⟩,hs⟩ := hall x hxr
    have hd := (single_atom h hg hu hc hi hx₀ hx₂).sub
      ((ref_atom h hg hu hc hi hx₀ hx₁).const_mul g)
    filter_upwards [hd.abs.eventually_lt_const hs] with a ha
    unfold F
    rw [sub_div, mul_div_assoc]
    exact ha.le)
  exact hb.mono fun _ ha => ha.trans_lt (half_lt_self hε)

theorem single_limit :
    Tendsto (fun p => single ν z c p.2 (short Δ p.1 p.2)) phase
      (𝓝 (powerKernel Δ 0 (image c) * slope ν z Δ)) := by
  have ht := (single_ref h hg hu hc hp).add
    ((ref_limit h hg hu hc).const_mul (powerKernel Δ 0 (image c)))
  simpa only [zero_add, sub_add_cancel] using ht

theorem single_mix :
    Tendsto (fun p => single ν z c p.2 (mix Δ p.1 p.2)) spread
      (𝓝 (powerKernel Δ 0 (image c) * slope ν z Δ)) := by
  refine (mean_limit (F := fun r a => single ν z c a (short Δ r a))
    (single_limit h hg hu hc hp)).congr fun p => ?_
  rw [single_sum ν z c p.2 (mix Δ p.1 p.2), sum_mix]
  exact congrArg (mean p.1) (funext fun r => single_sum ν z c p.2 (short Δ r p.2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
