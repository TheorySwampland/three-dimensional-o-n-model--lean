module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Band.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Rim.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Rim.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Spherical
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

/-! A smooth pair of nonnegative sources for a signed change
confined to the rim. Both have a common strip bound, including
after differences of the two opposite caps are combined. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rim

open Critical Critical.Interaction Real Set
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open Inversion (denominator denominator_pos)
open scoped ContDiff

variable {x : Point 2} {s d c T r : ℝ} {f : Point 2 → ℝ}

def collar (s : ℝ) (x : Point 2) := cut s (side x) * cut s (-time x) * cut s (-side x)

theorem collar_smooth (s : ℝ) : ContDiff ℝ ∞ (collar s) :=
  (((cut_smooth s).comp side_smooth).mul ((cut_smooth s).comp time_smooth.neg)).mul
    ((cut_smooth s).comp side_smooth.neg)

theorem collar_range (s : ℝ) (x : Point 2) : collar s x ∈ Icc (0:ℝ) 1 := by
  have hm {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) : a*b ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg ha.1 hb.1,(mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩
  exact hm (hm (cut_range _ _) (cut_range _ _)) (cut_range _ _)

theorem collar_support (hs : 0 < s) (h : collar s x ≠ 0) :
    |side x| ≤ 2*s ∧ time x ≤ 2*s := by
  rw [abs_le]
  have hh (z : ℝ) (hz : cut s z ≠ 0) : -2*s < z :=
    lt_of_not_ge fun hv => hz (cut_zero hs hv)
  have h₁ := hh _ (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  have h₂ := hh _ (right_ne_zero_of_mul (left_ne_zero_of_mul h))
  have h₃ := hh _ (right_ne_zero_of_mul h)
  constructor
  · constructor <;> linarith only [h₁,h₃]
  linarith only [h₂]

theorem collar_confined (hs : 0 < s) : Band.Confined (4*s) (collar s) := by
  intro θ p hp h
  have hx : 0 ≤ time (leafPoint θ p) :=
    div_nonneg (show 0 < leafPoint θ p 0 from hp).le (denominator_pos _).le
  obtain ⟨hz,ht⟩ := collar_support hs h
  have hd : denominator (leafPoint θ p) = Strip.den p := by
    rw [denominator,leafPoint_radius,Strip.den]
  have hd' := hd ▸ denominator_pos (leafPoint θ p)
  rw [side,abs_div,leafPoint_two,hd,abs_of_pos hd',div_le_iff₀ hd'] at hz
  rw [time,leafPoint_zero,hd,div_le_iff₀ hd'] at ht
  rw [time,leafPoint_zero,hd] at hx
  have h₁ : 0 ≤ sin θ * p 1 := by simpa only [zero_mul] using (le_div_iff₀ hd').mp hx
  have hb : |p 1| ≤ |cos θ * p 1| + |sin θ * p 1| := by
    apply le_of_sq_le_sq _ (by positivity)
    have hh := congrArg (· * (p 1)^2) (sin_sq_add_cos_sq θ)
    nlinarith only [hh,sq_abs (p 1),sq_abs (cos θ * p 1),sq_abs (sin θ * p 1),
      mul_nonneg (abs_nonneg (cos θ * p 1)) (abs_nonneg (sin θ * p 1))]
  rw [abs_of_nonneg h₁] at hb
  linarith only [hb,hz,ht]

def layer (d T s r : ℝ) (f : Point 2 → ℝ) (x : Point 2) :=
  collar s x * (T * Sphere.weight d x * (r+f x))

theorem layer_confined (hs : 0 < s) (d T r : ℝ) (f : Point 2 → ℝ) :
    Band.Confined (4*s) (layer d T s r f) := (collar_confined hs).mul _

theorem layer_upper (hT : 0 ≤ T) (hs : 0 < s) (hr : 0 ≤ r)
    (hf : ContDiff ℝ ∞ f) (hb : ∀ x, |side x| ≤ 2*s → |f x| ≤ r) :
    Upper d (2*T*r) (layer d T s r f) := by
  have hi (x) : layer d T s r f x ∈ Icc 0 (2*T*r*Sphere.weight d x) := by
    have hw := (Sphere.weight_pos d x).le
    by_cases hz : collar s x = 0
    · rw [layer,hz,zero_mul]
      exact ⟨le_rfl,by positivity⟩
    have hh := abs_le.mp (hb x (collar_support hs hz).1)
    have hc := collar_range s x
    have hp := mul_nonneg (mul_nonneg hT hw) (show 0 ≤ r + f x by linarith only [hh.1])
    refine ⟨mul_nonneg hc.1 hp,(mul_le_of_le_one_left hp hc.2).trans ?_⟩
    linarith only [mul_le_mul_of_nonneg_left hh.2 (mul_nonneg hT hw)]
  exact ⟨((collar_smooth s).mul
    ((contDiff_const.mul (Sphere.smooth_weight d)).mul (contDiff_const.add hf))).contDiffOn,
    fun x => (hi x).1,fun x => (hi x).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rim

/-! Read the perturbation on the same vacuum field as the
background. The leading odd part cancels before taking any
probabilistic norm. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rim

open Critical Filter MeasureTheory Set Real
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open Sphere (half)
open scoped ContDiff Topology

variable {Q : FieldLaw 2} {Δ v c T A B C D r s : ℝ}
    {F G W V f : Point 2 → ℝ} {X Y U Z : Lp ℝ 2 Q.toMeasure}
    {hu : Stress.UnitCovariance (Q.map fun w => v • w) Δ}

theorem upper_add (hf : Upper (3-Δ) A F) (hg : Upper (3-Δ) B G) :
    Upper (3-Δ) (A+B) (F+G) :=
  ⟨hf.smooth.add hg.smooth,fun x => add_nonneg (hf.nonneg x) (hg.nonneg x),
    fun x => (add_le_add (hf.le x) (hg.le x)).trans_eq (add_mul _ _ _).symm⟩

theorem reads_add (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hf : Upper (3-Δ) A F) (hg : Upper (3-Δ) B G)
    (hx : DensityReads hu (future.indicator F) X) (hy : DensityReads hu (future.indicator G) Y) :
    DensityReads hu (future.indicator (F+G)) (X+Y) := by
  have h := upper_add hf hg
  refine ⟨A+B,h.cut,h.exhaust,((hx.limit hΔ hf.exhaust).add (hy.limit hΔ hg.exhaust)).congr
    fun n => ?_⟩
  have he : h.cut n = hf.cut n + hg.cut n := by
    refine SchwartzMap.ext fun x => ?_
    change (F x+G x)*curb n x = F x*curb n x + G x*curb n x
    rw [add_mul]
  rw [he]
  exact (map_add (Stack.readLinear hu) _ _).symm

def Inside (s : ℝ) (F : Point 2 → ℝ) : Prop :=
  ∀ x ∈ future, F x ≠ 0 → side x^2 + time x^2 ≤ s^2

theorem layer_inside (hs : 0 < s) (d T r : ℝ) (f : Point 2 → ℝ) :
    Inside (4*s) (layer d T s r f) := by
  intro x hx hh
  obtain ⟨hz,ht⟩ := collar_support hs (left_ne_zero_of_mul hh)
  have h₀ : 0 ≤ time x := div_nonneg (show 0 < x 0 from hx).le (Inversion.denominator_pos _).le
  linarith only [pow_le_pow_left₀ (abs_nonneg _) hz 2,pow_le_pow_left₀ h₀ ht 2,
    sq_abs (side x),sq_nonneg s]

def Located (hu : Stress.UnitCovariance (Q.map fun w => v • w) Δ)
    (A s : ℝ) (U : Lp ℝ 2 Q.toMeasure) : Prop :=
  ∃ F G : Point 2 → ℝ, ∃ X Y : Lp ℝ 2 Q.toMeasure,
    Upper (3-Δ) A F ∧ Upper (3-Δ) A G ∧ Band.Confined s F ∧ Band.Confined s G ∧
    Inside s F ∧ Inside s G ∧
    DensityReads hu (future.indicator F) X ∧ DensityReads hu (future.indicator G) Y ∧ U = X-Y

theorem located_of_pair (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hT : 0 ≤ T) (hs : 0 < s) (hr : 0 ≤ r)
    (hf : ContDiff ℝ ∞ f) (hb : ∀ x, |side x| ≤ 2*s → |f x| ≤ r)
    (hw : Upper (3-Δ) C W) (hv : Upper (3-Δ) D V)
    (hx : DensityReads hu (future.indicator W) X) (hy : DensityReads hu (future.indicator V) Y)
    (he : ∀ x, W x - V x = collar s x * (T * Sphere.weight (3-Δ) x * f x)) :
    Located hu (2*T*r) (4*s) (X-Y) := by
  have h₁ := layer_upper (d := 3-Δ) hT hs hr hf hb
  have h₂ := layer_upper (d := 3-Δ) hT hs hr (f := fun _ => 0) contDiff_const
    (fun _ _ => by simpa only [abs_zero] using hr)
  obtain ⟨U,hU⟩ := h₁.reads hu hΔ
  obtain ⟨Z,hZ⟩ := h₂.reads hu hΔ
  refine ⟨_,_,U,Z,h₁,h₂,layer_confined hs _ _ _ _,layer_confined hs _ _ _ _,
    layer_inside hs _ _ _ _,layer_inside hs _ _ _ _,hU,hZ,?_⟩
  have heq : W + layer (3-Δ) T s r (fun _ => 0) = V + layer (3-Δ) T s r f := by
    funext x
    rw [Pi.add_apply,Pi.add_apply,layer,layer]
    linarith only [he x]
  have h₃ := reads_add hΔ hw h₂ hx hZ
  rw [heq] at h₃
  have hh := h₃.unique hΔ (reads_add hΔ hv h₁ hy hU)
  rw [sub_eq_sub_iff_add_eq_add]
  exact hh.trans (add_comm _ _)

theorem located (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hT : 0 ≤ T) (hs : 0 < s) (hs' : s ≤ 1/4)
    (hc : |c| < 1) (hw : Upper (3-Δ) C (source (3-Δ) T (edge (3-Δ) c s)))
    (hx : DensityReads hu (future.indicator (source (3-Δ) T (edge (3-Δ) c s))) X) :
    Located hu (2*T*(2*slope (3-Δ)*s)) (4*s) (X-T • half hu) := by
  have hd : 0 < 3-Δ := by linarith only [hΔ.2]
  have hΔ' : Δ ∈ Ioo (0:ℝ) (3/2) := ⟨hΔ.1,by linarith only [hΔ.2]⟩
  have hh := cap_smooth hc side_smooth.neg (fun x => (abs_neg _).trans_le (side_abs x)) (3-Δ)
  refine located_of_pair hΔ' hT hs (mul_nonneg (mul_nonneg zero_le_two (slope_pos hd).le) hs.le)
    (hh.sub (contDiff_const (c := (1:ℝ)))) (fun x hz =>
      (both hd hc.le hs' ((abs_neg _).trans_le hz)).1)
    hw (Upper.spherical _ hT) hx (spherical_reads hu hΔ' hT) (fun x => ?_)
  simp only [source,edge,bridge,collar,Function.comp_apply]
  ring

theorem located_pair (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hT : 0 ≤ T) (hs : 0 < s) (hs' : s ≤ 1/4)
    (hc : |c| < 1) (hw : Upper (3-Δ) C (source (3-Δ) T (edge (3-Δ) c s)))
    (hv : Upper (3-Δ) D (source (3-Δ) T (edge (3-Δ) (-c) s)))
    (hx : DensityReads hu (future.indicator (source (3-Δ) T (edge (3-Δ) c s))) X)
    (hy : DensityReads hu (future.indicator (source (3-Δ) T (edge (3-Δ) (-c) s))) Y) :
    Located hu (2*T*(8*curve (3-Δ)*s^2)) (4*s)
      ((X-T • half hu)+(Y-T • half hu)) := by
  have hd : 0 < 3-Δ := by linarith only [hΔ.2]
  have hΔ' : Δ ∈ Ioo (0:ℝ) (3/2) := ⟨hΔ.1,by linarith only [hΔ.2]⟩
  have hh (a : ℝ) (ha : |a| < 1) :=
    cap_smooth ha side_smooth.neg (fun x => (abs_neg _).trans_le (side_abs x)) (3-Δ)
  have h₀ := Upper.spherical (3-Δ) hT
  have h₁ := spherical_reads hu hΔ' hT
  rw [show X - T • half hu + (Y - T • half hu) = X+Y - (T • half hu + T • half hu) by abel]
  refine located_of_pair hΔ' hT hs
    (mul_nonneg (mul_nonneg (by norm_num) (curve_pos hd).le) (sq_nonneg _))
    (((hh c hc).add (hh (-c) (by rwa [abs_neg]))).sub (contDiff_const (c := (2:ℝ))))
    (fun x hz => (both hd hc.le hs' ((abs_neg _).trans_le hz)).2)
    (upper_add hw hv) (upper_add h₀ h₀) (reads_add hΔ' hw hv hx hy)
    (reads_add hΔ' h₀ h₀ h₁ h₁) (fun x => ?_)
  simp only [Pi.add_apply,source,edge,bridge,collar,Function.comp_apply]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rim
end
