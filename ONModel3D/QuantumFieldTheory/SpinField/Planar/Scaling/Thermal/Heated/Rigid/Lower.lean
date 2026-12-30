module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin.Germ
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Cutoff
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! On any orbit with conformal endpoints the infrared detector forces
large point readings at arbitrarily large fixed inner radii. Only one
pair of dipoles is used. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Reheat Reheat.Probe
open Infrared.Correlation (interior geometry)
open Infrared.Correlation renaming outer → exterior
open Infrared.Continuity (Detects)
open scoped Topology

/-- A point measurement larger than the upper power, with the large
radius chosen after the inner radius. -/
def Large (P : FieldLaw 2) : Prop :=
  ∃ᶠ r : ℝ in atTop, ∃ hr : 0 < r, ∃ᶠ s : ℝ in atTop,
    ∃ v ∈ Heat.base P interior exterior ⟨r,hr⟩ s, s ^ (-(47:ℝ)/16) < |v|

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q P : FieldLaw 2} {η c C D γ : ℝ} {M : ℝ → ℝ → ℝ}

theorem large_of_detection (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P)
    (hT : Tendsto (Unit.T ν) atTop atTop)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0))
    (ho : Orbit P (profile P) η) (hL : Laws S P η)
    (hγ : 0 < γ) (hD : 1 ≤ D) (hw : Infrared.WallBound M D)
    (hc : ∀ r, 1 ≤ r → ∀ s, r ≤ s →
      0 ≤ Infrared.covariance P (profile P) interior exterior r s ∧
      Infrared.covariance P (profile P) interior exterior r s ≤ D * M r s ∧ M r (2*s) ≤ D * M r s)
    (hdet : ∀ Y ∈ Infrared.cluster P (profile P),
      Detects P (profile P) M interior exterior Y (energy Y) (energy Y + γ)) : Large P := by
  have hs (Y) (hY : Y ∈ Infrared.cluster P (profile P)) : ∃ Δ, Scales Y Δ :=
    ⟨_,hL.scales hY⟩
  have hx := ho.extracts hs
  have hb := Infrared.Correlation.budget_pos Infrared.Correlation.windows
  have hE := Infrared.Continuity.continuous ho hs hb.le (hL.radial hS ho)
    (zero_lt_one.trans_le hD) hw (fun r hr s hs => ⟨(hc r hr s hs).1,(hc r hr s hs).2.1⟩)
    (fun Y hY => ⟨_,le_add_of_nonneg_right hγ.le,hdet Y hY⟩)
  have he (Y) (hY : Y ∈ Infrared.cluster P (profile P)) : energy Y ≤ 11/4 := by
    have hh := (lt_min_iff.mp (hL.endpoint hS hY).1).2
    linarith only [hh]
  obtain ⟨d,hd,hcompact,hd'⟩ := hx.choose ho.strict.positive hE he
  have hproj : Infrared.Projection P (profile P) d M interior exterior γ := by
    intro r T z Y Δ e hl
    have hY : Y ∈ Infrared.cluster P (profile P) := ⟨T,hl.large,hl.field.1⟩
    rw [hd' _ _ _ _ hl]
    exact hdet Y hY r T z hl.large hl.field
  have hcmp := Infrared.Comparison.of_wall hγ.le (fun s _ => hd s) hD hc
  obtain ⟨φ,Y,Δ,e,_,hl⟩ := hcompact (fun i : ℕ => (i:ℝ)) tendsto_natCast_atTop_atTop
  have hY : Y ∈ Infrared.cluster P (profile P) := ⟨_,hl.large,hl.field.1⟩
  obtain rfl := hd' _ _ _ _ hl
  obtain ⟨α,hα,a,ha,hr⟩ := hL.radial hS ho Y hY Δ (hl.scales hx)
  have hu := Infrared.Continuity.envelope ho hx hl.large hl.field (hl.scales hx) hr hα hw
    (le_add_of_nonneg_right hγ.le) (hdet Y hY)
  obtain ⟨k,_,hk⟩ := Infrared.Origin.lower ho.strict.positive hγ (fun s _ => hd s) hcmp
    (hproj.moving hcompact) hu hw hl hα ha hr
  intro hsmall
  obtain ⟨i,hi,⟨a,ha,hlo⟩,hi'⟩ := ((hl.large.eventually_gt_atTop 0).and
    (hk.and (hl.large.eventually hsmall))).exists
  have hA : Heat.Separated exterior :=
    ⟨geometry.outer.1.1,geometry.outer.2.1,geometry.apart_outer⟩
  have hd := Heat.readings_of_heated hν hS hp h hT zero_le_one hz ho.strict.relative
    geometry.inside geometry.apart_inner geometry.distant.outside hA hi
  obtain ⟨K,_,hK⟩ := (Heat.smearing_of_readings (vanishing_reciprocal h.strict h.pos)
    hS h.heated ho.strict.relative geometry.inner hA hi hd).pairing hA ho.strict.relative hi
  let R := (2:ℝ)^k * (φ i : ℝ)
  have hR : 0 < R := mul_pos (by positivity) hi
  have ht : Tendsto (fun j : ℕ => (2:ℝ)^j * R) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hR
  have hsmall' := not_frequently.mp (show ¬ ∃ᶠ s in atTop,
      ∃ v ∈ Heat.base P interior exterior ⟨(φ i:ℝ),hi⟩ s, s ^ (-(47:ℝ)/16) < |v| from
    fun h' => hi' ⟨hi,h'⟩)
  refine incompatible_dyadic (cov := fun j => Infrared.covariance P (profile P) interior exterior
    (φ i) (2^j * R)) (C := K) hR ha ?_
  filter_upwards [ht.eventually hK,ht.eventually hsmall',ht.eventually_gt_atTop 0] with j hj hv hpos
  exact ⟨hlo j,(le_abs_self _).trans (hj _ (by positivity) fun v he =>
    le_of_not_gt fun hgt => hv ⟨v,he,hgt⟩)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid
