module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Dilation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two uniform sums suffice. The two caps have the same local
strength. Their excesses agree exactly, so the odd errors in the
generator and in the narrow tube can cancel separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near

open Critical Filter Real Set
open Planar.Recovery.Plane (space)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (Approximable)
open UniqueCFT.Modular.Inclusion (Ground)
open Loop.Source (strength hemisphere)
open scoped Topology

def width (Δ T : ℝ) := (T^(1/(3-Δ)))^(-(9999/10000:ℝ))

theorem range {Δ : ℝ} (hd : Δ < 3) :
    ∃ κ l : ℝ, κ < 1 ∧ 0 < l ∧ ∀ r ∈ interval, |cos r| ≤ κ ∧
      ∀ T : ℝ, 0 < T → l*T ≤ strength (1/(3-Δ)) T r ∧ strength (1/(3-Δ)) T r ≤ T := by
  have he : interval.Nonempty := ⟨1,by norm_num [interval]⟩
  obtain ⟨a,ha,hA⟩ := isCompact_Icc.exists_isMaxOn he continuous_cos.abs.continuousOn
  obtain ⟨b,hb,hB⟩ := isCompact_Icc.exists_isMinOn he continuous_sin.continuousOn
  have hs (x) (hx : x ∈ interval) := sin_pos_of_pos_of_lt_pi (in_arc hx).1 (in_arc hx).2
  refine ⟨|cos a|,sin b ^ (3-Δ),?_,rpow_pos_of_pos (hs _ hb) _,fun r hr =>
    ⟨hA hr,fun T hT => ?_⟩⟩
  · have h := sq_pos_of_pos (hs _ ha)
    nlinarith only [h,sin_sq_add_cos_sq a,sq_abs (cos a)]
  rw [strength,one_div,inv_inv,mul_comm _ T]
  exact ⟨mul_le_mul_of_nonneg_left (rpow_le_rpow (hs _ hb).le (hB hr) (sub_nonneg.mpr hd.le)) hT.le,
    mul_le_of_le_one_right hT.le (rpow_le_one (hs _ hr).le (sin_le_one r) (sub_nonneg.mpr hd.le))⟩

variable {Q : FieldLaw 2} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {G : Ground H} {J : space Q →ₗᵢ[ℂ] H}
    {Δ v : ℝ} {hu : Stress.UnitCovariance (Q.map fun w => v • w) Δ}
    {ξ : ℝ → H} {F : ℝ → ℝ}

def Averages (hu : Stress.UnitCovariance (Q.map fun w => v • w) Δ)
    (G : Ground H) (J : space Q →ₗᵢ[ℂ] H) (F : ℝ → ℝ) : Prop :=
  ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ T in atTop, ∀ r ∈ interval,
    let d := 3-Δ
    let s := width Δ T
    let U := strength (1/d) T r
    let K := fun c => skew hu G J U (bridge d c s)
    let R := fun c => cost hu G J (source d U (rim d c s))
    |K (cos r) + K (-cos r) - (charge F Δ T r + charge F Δ T (π-r) -
      2 * charge F Δ U (π/2))| ≤ e T ∧
    |R (cos r) + R (-cos r) - 2 * cost hu G J (fun x => U * Sphere.weight d x)| ≤ e T

private theorem combine {a b K L R S x y z u E δ ε : ℝ}
    (h : E = x-a) (h' : E = y-b) (ha : |a-K-R| ≤ δ) (hb : |b-L-S| ≤ δ)
    (hk : |K+L-(x+y-2*z)| ≤ ε) (hr : |R+S-2*u| ≤ ε) :
    |E-(z-u)| ≤ δ+ε := by
  rw [abs_le] at ha hb hk hr ⊢
  constructor <;> linarith only [h,h',ha.1,ha.2,hb.1,hb.2,hk.1,hk.2,hr.1,hr.2]

theorem of_averages (hr : FirstZero.RegularLaw (Q.map fun w => v • w)) (hd : Δ ∈ Ioo (0:ℝ) 1)
    (hm : Approximable (planeNet G.net (Metric.ball 0 2))) (hΩ : ‖G.vacuum‖ = 1)
    (hp : Priced hu G J) (hh : Condition.Close.Uniform hu G J)
    (hc : ∀ᶠ T in atTop, ContinuousOn (excess G ξ F Δ T) interval)
    (hs : ∀ᶠ T in atTop, ∀ r ∈ interval, excess G ξ F Δ T r = excess G ξ F Δ T (π-r))
    (hg : ∀ T : ℝ, 0 < T → hemisphere (1/(3-Δ)) F T = charge F Δ T (π/2) -
      cost hu G J (fun x => T * Sphere.weight (3-Δ) x))
    (hf : ∀ T : ℝ, 0 < T → ∀ r ∈ Ioo 0 π, excess G ξ F Δ T r = charge F Δ T r -
      cost hu G J (radial (3-Δ) (strength (1/(3-Δ)) T r) (cap (3-Δ) (cos r))))
    (h : Averages hu G J F) : Level.Near G ξ F Δ := by
  have hδ : Δ < 3 := by linarith only [hd.2]
  obtain ⟨κ,l,hκ,hl,hR⟩ := range hδ
  obtain ⟨e,he,hE⟩ := h
  let C := 2*price Δ ((1-κ)^(-(3-Δ)))
  have hC : Tendsto (fun T : ℝ => C/T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine ⟨fun T => C/T + e T,by simpa only [add_zero] using hC.add he,?_⟩
  have hb := bridge_error hr hd hm hΩ hp hh hl hκ (show (9999/10000:ℝ) < 1 by norm_num)
  filter_upwards [hb,hE,hc,hs,eventually_ge_atTop 1] with T hB hE h₁ h₂ hT
  refine ⟨h₁,fun r hrr => ?_⟩
  have hT' := zero_lt_one.trans_le hT
  have hm' := one_le_rpow hT (one_div_pos.mpr (sub_pos.mpr hδ)).le
  have hw : width Δ T ≤ 1 := rpow_le_one_of_one_le_of_nonpos hm' (by norm_num)
  obtain ⟨hk,hu'⟩ := hR r hrr
  obtain ⟨hu₀,hu₁⟩ := hu' T hT'
  have h₃ := (h₂ r hrr).trans (hf T hT' _ (arc_reflect (in_arc hrr)))
  rw [show strength (1/(3-Δ)) T (π-r) = strength (1/(3-Δ)) T r by
    rw [strength,strength,sin_pi_sub],cos_pi_sub] at h₃
  rw [hg _ ((mul_pos hl hT').trans_le hu₀)]
  exact combine (hf T hT' _ (in_arc hrr)) h₃
    (hB _ le_rfl hw _ _ hk hu₀ hu₁)
    (hB _ le_rfl hw _ _ (by rw [abs_neg]; exact hk) hu₀ hu₁)
    (hE r hrr).1 (hE r hrr).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near
end
