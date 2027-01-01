module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Native
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Portal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! For an uncompensated contribution record the original location
and the first physical radius at which it is needed. Its entire
covering ball then avoids the previously paid sections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Mixed.Terminal
open MeasureTheory Metric Set
open Atlas (area)
open Atlas.Gap (cover cover_measurable)
open QFTInfra.Foundation (radius)
variable {g : Graph} {z w : Atlas.Space} {K C B D R s r : ℝ}
    {U V : Set Atlas.Space}

variable {A T : Section}

open Network.Volume (mass mass_finite balls center dist_center omega measurable_center unitVolume)
variable {v : Family} {c : Point 2}

def Active (g : Graph) (z : Atlas.Space) (K : ℝ) (A : Section) (x : Item) :=
  ∃ j, g.initialScale j ≤ K*x.first ∧
    dist (Atlas.chart z x.center) (g.point j) + x.first ≤ K*x.first ∧
    ∀ r, K*x.first ≤ r → Disjoint (ball (g.point j) r) (A r)

theorem Active.trace {x : Item} (h : Active g z K A x) :
    ∃ j, g.initialScale j ≤ K*x.first ∧
      dist (Atlas.chart z x.center) (g.point j) + x.first ≤ K*x.first := by
  obtain ⟨j,hj,h₁,_⟩ := h
  exact ⟨j,hj,h₁⟩

theorem mass_bound (h : All (Active g z K T) v) (hk : 1 ≤ K)
    (hz : ‖z‖ = 1) (hv : ∀ i, radius (v.2 i).center ≤ C)
    (hm : Valid A) (hf : Confined z v D U)
    (ha : A (K*r) = (U ∩ cover g.point g.initialScale (K*r)) \ T (K*r))
    (hr : r ≤ D) (hD : D ≤ C) :
    mass (fun i => (v.2 i).center) (fun i => (v.2 i).first) r ≤
      (1+C^2)^3 * area.real (A (K*r)) := by
  let S := balls (fun i => (v.2 i).center) (fun i => (v.2 i).first) r
  let W := Network.Volume.center ⁻¹' S
  have hs : MeasurableSet S := Network.Volume.measurableSet_balls ..
  have hw : volume W = volume S :=
    (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage hs.nullMeasurableSet
  unfold Network.Volume.mass
  change volume.real S ≤ _
  rw [measureReal_def,← hw]
  refine Atlas.area_lower hz (hm.measurable _) (measurable_center hs) ?_ ?_
  · intro x hx
    obtain ⟨j,hj,ht⟩ := mem_iUnion.mp (show Network.Volume.center x ∈ S from hx)
    rw [mem_ball,dist_center] at ht
    have ht' := (Atlas.chart_short z x (v.2 j).center).trans_lt ht
    obtain ⟨i,h₁,h₂,h₃⟩ := h j
    have hl := mul_le_mul_of_nonneg_left hj (zero_le_one.trans hk)
    have hn : Atlas.chart z x ∈ ball (g.point i) (K*r) := by
      apply mem_ball.mpr
      linarith only [h₂,ht',mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr hk),
        dist_triangle (Atlas.chart z x) (Atlas.chart z (v.2 j).center) (g.point i)]
    rw [ha]
    exact ⟨⟨hf j (mem_ball.mpr (ht'.trans_le hr)),mem_iUnion.mpr ⟨i,h₁.trans hl,hn⟩⟩,
      fun hy => Set.disjoint_left.mp (h₃ _ hl) hn hy⟩
  intro x hx
  obtain ⟨i,_,hd⟩ := mem_iUnion.mp (show Network.Volume.center x ∈ S from hx)
  rw [mem_ball,dist_center] at hd
  have hu := dist_triangle (Network.Volume.center x) (Network.Volume.center (v.2 i).center) (Network.Volume.center 0)
  simp only [dist_center,sub_zero] at hu
  linarith only [hu,hv i,hd,hr,hD]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end

/-! Only small radii require a disjoint charge. The rest of a
bounded diagram fits in one ball at a comparable scale. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Mixed.Terminal
open MeasureTheory Metric Set
open Atlas (area)
open Atlas.Gap (cover cover_measurable)
open QFTInfra.Foundation (radius)
variable {g : Graph} {z w : Atlas.Space} {K C B D R s r : ℝ}
    {U V : Set Atlas.Space}

variable {A T : Section}

open Network.Volume (mass mass_finite balls center dist_center omega measurable_center unitVolume)
variable {v : Family} {c : Point 2}

theorem small_ball (hv : ∀ i, radius ((v.2 i).center-c) ≤ 9*R) (hp : 0 < R)
    (hr : r ≤ 18*R) :
    mass (fun i => (v.2 i).center) (fun i => (v.2 i).first) r ≤
      (27*R)^3 * unitVolume := by
  rw [← Network.Volume.ball_volume (Network.Volume.center c) (by positivity : 0 < 27*R)]
  refine measureReal_mono ?_ measure_ball_lt_top.ne
  intro x hx
  obtain ⟨i,_,hi⟩ := mem_iUnion.mp hx
  rw [mem_ball] at hi ⊢
  refine (dist_triangle x (Network.Volume.center (v.2 i).center) (Network.Volume.center c)).trans_lt ?_
  rw [dist_center]
  linarith only [hi,hr,hv i]

def waste (C : ℝ) := 18*(27:ℝ)^3 * unitVolume * C^4

theorem beyond (hv : ∀ i, radius ((v.2 i).center-c) ≤ 9*R) (hp : 0 < R)
    (ht : 0 < D) (hD : D ≤ 18*R) (hc : R ≤ C*D) :
    gaps v.2 (18*R) ≤ gaps v.2 D + waste C := by
  let f := Network.Volume.density (fun i => (v.2 i).center) (fun i => (v.2 i).first)
  let a := (27*R)^3 * unitVolume / D^4
  have hn : 0 ≤ a := div_nonneg
    (mul_nonneg (by positivity) Network.Volume.unitVolume_pos.le) (by positivity)
  have hf : IntegrableOn f (Ioc 0 (18*R)) := Network.Volume.integrable _ _ _ fun i =>
    (v.2 i).first_pos
  have hs : IntegrableOn ((Ioc 0 D).indicator f) (Ioc 0 (18*R)) := hf.indicator measurableSet_Ioc
  have ha : IntegrableOn (fun _ => a) (Ioc 0 (18*R)) := integrableOn_const (measure_Ioc_lt_top.ne)
  have hu (t) (ht' : t ∈ Ioc 0 (18*R)) : f t ≤ (Ioc 0 D).indicator f t + a := by
    by_cases hh : t ≤ D
    · rw [indicator_of_mem (Set.mem_Ioc.mpr ⟨ht'.1,hh⟩)]
      exact le_add_of_nonneg_right hn
    rw [indicator_of_notMem (fun h => hh (Set.mem_Ioc.mp h).2),zero_add]
    exact div_le_div₀
      (mul_nonneg (by positivity) Network.Volume.unitVolume_pos.le) (small_ball hv hp ht'.2) (by positivity)
      (pow_le_pow_left₀ ht.le (le_of_not_ge hh) _)
  refine (setIntegral_mono_on hf (hs.add ha) measurableSet_Ioc hu).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hs ha,integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr (Ioc_subset_Ioc_right hD)]
  refine add_le_add le_rfl ?_
  rw [setIntegral_const,Real.volume_real_Ioc_of_le (by positivity),sub_zero,smul_eq_mul]
  have hh : R/D ≤ C := (div_le_iff₀ ht).mpr hc
  have hh' := pow_le_pow_left₀ (div_nonneg hp.le ht.le) hh 4
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh'
    (mul_nonneg (by positivity : 0 ≤ (18:ℝ)*27^3) Network.Volume.unitVolume_pos.le))
  unfold a
  apply le_of_eq
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end

/-! Debit exactly the difference between the enclosing clipped
region and the previously used parts. A single additive allowance
pays the radii above the cut. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Mixed.Terminal
open MeasureTheory Metric Set
open Atlas (area)
open Atlas.Gap (cover cover_measurable)
open QFTInfra.Foundation (radius)
variable {g : Graph} {z w : Atlas.Space} {K C B D R s r : ℝ}
    {U V : Set Atlas.Space}

variable {A T : Section}

open Network.Volume (mass mass_finite balls center dist_center omega measurable_center unitVolume)
variable {v : Family} {c : Point 2}

theorem local_gap (h : All (Active g z K T) v) (hk : 1 ≤ K)
    (hz : ‖z‖ = 1) (hv : ∀ i, radius (v.2 i).center ≤ 18)
    (ht : Valid T) (hm : MeasurableSet U) (hf : Confined z v D U)
    (ha : T ≤ clip g U (K*D))
    (hd : 0 ≤ D) (hD : D ≤ 18) (hs : K*D ≤ s) :
    gaps v.2 D ≤ inflation K * (paid (clip g U (K*D)) s - paid T s) := by
  have hu := valid_clip g hm (K*D)
  have hh := hu.unspent ht ha
  have hp := zero_lt_one.trans_le hk
  rw [← hu.deduct ht ha]
  refine (dilation (H := (1+(18:ℝ)^2)^3) (C := K)
    (f := mass (fun i => (v.2 i).center) (fun i => (v.2 i).first))
    (g := fun r => area.real (Unspent (clip g U (K*D)) T r))
    (Network.Volume.integrable _ _ D (fun i => (v.2 i).first_pos))
    (hh.integrable _) hd hp ?_).trans
      (mul_le_mul_of_nonneg_left (hh.mono hs) (by positivity))
  intro r hr
  apply mass_bound h hk hz hv hh hf _ hr.2 hD
  rw [Unspent,clip,ite_eq_left (mul_le_mul_of_nonneg_left hr.2 hp.le)]

theorem debit (h : All (Active g z K T) v) (hk : 1 ≤ K)
    (hz : ‖z‖ = 1) (hv : ∀ i, radius (v.2 i).center ≤ 18)
    (ht : Valid T) (hm : MeasurableSet U) (hf : Confined z v (18*r) U)
    (ha : T ≤ clip g U (R/2))
    (hr : 0 < R) (hl : R ≤ r) (hc : r ≤ 2*C*R) (hu : r ≤ 1) (hs : R/2 ≤ s)
    (hx : ∀ i, radius ((v.2 i).center-c) ≤ 9*r)
    (hd : breadth B v.2 ≤ 18*r) :
    gaps v.2 (breadth B v.2) ≤
      inflation K * (paid (clip g U (R/2)) s - paid T s) + waste (4*K*C) := by
  have hp := zero_lt_one.trans_le hk
  let D := (R/2)/K
  have he : K*D = R/2 := mul_div_cancel₀ _ hp.ne'
  have ht' : 0 < D := div_pos (half_pos hr) hp
  have hr' : 0 < r := hr.trans_le hl
  have hd' : D ≤ 18*r := by linarith only [div_le_self (half_pos hr).le hk,hl,hr]
  have ha' : T ≤ clip g U (K*D) := by rwa [he]
  have hf' : Confined z v D U := fun i => (ball_subset_ball hd').trans (hf i)
  have h₁ := local_gap h hk hz hv ht hm hf' ha' ht'.le
    (by linarith only [hd',hu]) (he.trans_le hs)
  rw [he] at h₁
  refine (omega_mono (z := fun i => (v.2 i).center) (fun i => (v.2 i).first_pos) hd).trans
    ((beyond hx hr' ht' hd' ?_).trans (add_le_add h₁ le_rfl))
  have hh := congrArg (fun x => 4*C*x) he
  linarith only [hh,hc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end
