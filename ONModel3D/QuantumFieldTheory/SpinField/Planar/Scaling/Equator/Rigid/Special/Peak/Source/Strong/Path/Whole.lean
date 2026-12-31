module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Path.Cost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Compact interpolating fields have a whole-chart envelope.
The constants in this envelope need not be uniform; the local
two-endpoint bounds are uniform. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (cut cut_mem cut_zero cut_one cut_smooth cut_compact PositiveSource)
open Expansion (affine)
open scoped Topology Classical

namespace Centered

variable {d L R D t : ℝ} {n k : ℕ} {x y : Point 2}

variable {f : Point 2 → ℝ}

theorem whole (hc : Continuous f) (hf : HasCompactSupport f) : Optics.Whole f := by
  have he : HasCompactSupport (f / Decay.density) := by
    rw [div_eq_mul_inv]
    exact hf.mul_right
  obtain ⟨C,hC⟩ := he.exists_bound_of_continuous
    (hc.div Decay.smooth (fun x => (Decay.positive x).ne'))
  have hp : 0 < max 1 C := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨_,hp,⟨one_pos,le_rfl⟩,hp,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    hc.measurable,fun x => ?_⟩
  specialize hC x
  rw [Pi.div_apply,Real.norm_eq_abs,abs_div,abs_of_pos (Decay.positive x)] at hC
  exact (div_le_iff₀ (Decay.positive x)).mp (hC.trans (le_max_right ..))

theorem regular (d L : ℝ) (hR : 1 ≤ R) (k : ℕ) :
    (ContDiff ℝ 1 (base R) ∧ HasCompactSupport (base R)) ∧
    ContDiff ℝ 1 (direction d L R k) ∧ HasCompactSupport (direction d L R k) := by
  have hr := zero_lt_one.trans_le hR
  have hf : ContDiff ℝ 1 (base R) := (cut_smooth _).of_le (by simp)
  have hc : HasCompactSupport (base R) := cut_compact (by positivity)
  have hd : ContDiff ℝ 1 (drop d L) :=
    contDiff_const.mul (contDiff_const.sub (Strong.smooth d L 0))
  exact ⟨⟨hf,hc⟩,hf.mul ((contDiff_const.mul hd).div_const _),
    hc.mul_right (f' := fun x => 2 * drop d L x / R^k)⟩

theorem positive (hc : Continuous f) (hf : HasCompactSupport f)
    (h : ∀ x, f x ∈ Icc 0 ceiling) : PositiveSource f ceiling :=
  ⟨⟨hc.integrable_of_hasCompactSupport hf,hf⟩,h⟩

theorem test (hd : d ∈ Icc 2 3) (hL : 0 < L) (hR : 1 ≤ R) (hk : 1 ≤ k) (ht : |t| ≤ 1)
    (hb : ∀ z, direction d L R k z ∈ Icc 0 (base R z)) :
    PositiveSource (affine (base R) (direction d L R k) t) ceiling ∧
    ∀ x, ‖x‖ ≤ R → Test (affine (base R) (direction d L R k) t) 0 200 x := by
  obtain ⟨⟨hs,hc⟩,hv,he⟩ := regular d L hR k
  let w := affine (base R) (direction d L R k) t
  have hw : ContDiff ℝ 1 w := hs.add (hv.const_smul t)
  have hh : HasCompactSupport w := hc.add (he.smul_left (f := fun _ => t))
  have hbd : ∀ z, w z ∈ Icc 0 ceiling := bounded (fun z => cut_mem _ _) hb ht
  refine ⟨positive hw.continuous hh hbd,fun x hx => ⟨whole hw.continuous hh,hbd,hw,
    continuous_const,le_rfl,by simp,fun z hz y hy => ?_⟩⟩
  have hz' := norm_le_norm_sub_add z x
  have hy' := norm_le_norm_sub_add y z
  rw [← dist_eq_norm] at hz' hy'
  exact varies hd hL hR hk ht (by linarith only [hy',hz',hy,hz,hx])
    (by linarith only [hz',hz,hx])

end Centered

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
