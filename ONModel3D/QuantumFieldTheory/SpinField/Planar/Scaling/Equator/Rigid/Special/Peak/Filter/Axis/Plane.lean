module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Axis.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Heat
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The heat semigroup carries a pure radial output to any later
height. A left derivative then fixes the derivative from both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Ray

open Equator.Peak.Wall.Width (output)
open Thermal.Dose.Transport.Physical (unitRadial)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Thermal.Dose.Transport.Physical (Heats radial radial_apply)
open Filter Set
open Real (exp log)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {x y : H} {a b r s t w : ℝ}

def plane (J : Conjugation H) (l : Flow (Motion H)) (p : ℝ → H →L[ℂ] H) (a : ℝ) : H →L[ℂ] H :=
  (l (log (2*a))).toContinuousLinearEquiv.toContinuousLinearMap.comp (J.push (p 1))

theorem plane_apply (a : ℝ) (x : H) : plane J l p a x = output J l p a x := rfl

variable (hh : Heats J l p)
include hh

theorem heat_layer {d : ℝ} (hx : x ∈ layer (unitRadial J l p) d)
    (ha : 0 < a) (ht : 0 ≤ t) :
    p t (a^(-d) • output J l p a x) = (a+t)^(-d) • output J l p (a+t) x := by
  have hr : a/(a+t) ∈ Ioc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
  rw [ContinuousLinearMap.map_smul_of_tower, heat_output hh ha ht, layer_power hh hx hr,
    ← plane_apply, ContinuousLinearMap.map_smul_of_tower, smul_smul, plane_apply,
    Real.div_rpow ha.le (by positivity), Real.rpow_neg ha.le, Real.rpow_neg (by positivity),
    ← mul_div_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos ha _).ne', one_div]

theorem heat_tendsto {ι : Type*} {u : Filter ι} {q : ι → ℝ} {Y : ι → H}
    (hq : Tendsto q u (𝓝[>] 0)) (hy : Tendsto Y u (𝓝 y)) :
    Tendsto (fun i => p (q i) (Y i)) u (𝓝 y) := by
  refine ((hh.strong y).comp hq).congr_dist
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (by
      simpa only [dist_self] using (tendsto_const_nhds (x := y)).dist hy))
  filter_upwards [hq.eventually self_mem_nhdsWithin] with i hi
  rw [Function.comp_apply, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact hh.contract _ (le_of_lt hi) _

theorem derivative_of_left {f : ℝ → H} (ha : 0 < a)
    (hf : ∀ b > (0:ℝ), ∀ t ≥ (0:ℝ), p t (f b) = f (b+t))
    (hl : HasDerivWithinAt f y (Ioo 0 a) a) : HasDerivAt f y a := by
  have h₁ : Tendsto (slope f a) (𝓝[<] a) (𝓝 y) := by
    have hn : a ∉ Ioo 0 a := fun h => lt_irrefl _ h.2
    exact ((hasDerivWithinAt_iff_tendsto_slope' hn).mp hl).mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Ioo_mem_nhdsLT ha)))
  refine hasDerivAt_iff_tendsto_slope_left_right.mpr ⟨h₁,?_⟩
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] a) (𝓝 a) := nhdsWithin_le_nhds
  have hq : Tendsto (fun t => t-a) (𝓝[>] a) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hid.sub_const a,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_pos.mpr ht
  have hr : Tendsto (fun t => 2*a-t) (𝓝[>] a) (𝓝[<] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [two_mul, add_sub_cancel_right] using hid.const_sub (2*a)
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 2*a-t < a
    linarith [show a < t from ht]
  refine (heat_tendsto hh hq (h₁.comp hr)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show a < 2*a by linarith)] with t ht
  have hst := sub_nonneg.mpr ht.1.le
  rw [Function.comp_apply, slope, slope, vsub_eq_sub, vsub_eq_sub,
    ContinuousLinearMap.map_smul_of_tower, map_sub, hf _ (sub_pos.mpr ht.2) _ hst, hf _ ha _ hst,
    show 2*a-t+(t-a)=a by ring, add_sub_cancel, show 2*a-t-a = -(t-a) by ring,
    inv_neg, neg_smul, ← smul_neg, neg_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Ray
end
