module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Kinematics
public import UniqueCFT.Conformal.Modular.Sector.OpeningRate
public import UniqueCFT.Geometry.Pulse.Dilation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Dilating a unit disk with two arms of constant speed divides the
speed by the scale. The disk rate is therefore the same reading at every
physical radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Ray

open Set Real Filter
open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse
open UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy.Pulse
open Loop.Time.Lower Loop.Time.Lower.Scale
open scoped Pointwise Topology

private theorem orient_scale (r x : ℝ) (i : Bool) : orient i (r*x) = r * orient i x := by
  cases i <;> simp

private theorem width_scale {r : ℝ} (hr : 0 < r) (u : ℝ) : width r (r*u) = r * width 1 u := by
  rw [width,width,show r^2-(r*u)^2 = r^2*(1^2-u^2) by ring,Real.sqrt_mul (sq_nonneg r),
    Real.sqrt_sq hr.le]

private theorem rim_scale {r : ℝ} (hr : 0 < r) (i : Bool) (u : ℝ) :
    rim r i (r*u) = r • rim 1 i u := by
  simp only [rim,width_scale hr,orient_scale,Prod.smul_mk,smul_eq_mul]

private theorem cap_scale {r : ℝ} (hr : 0 < r) (i : Bool) (a b c u : ℝ) :
    cap r i (r*a) b (r*c) (r*u) = r • cap 1 i a b c u := by
  simp only [cap,width_scale hr,← orient_scale,Prod.smul_mk,smul_eq_mul,Prod.mk.injEq]
  exact ⟨by ring,by congr 1; ring,trivial⟩

private theorem interval_scale {r : ℝ} (hr : 0 < r) (u : ℝ) :
    r*u ∈ Icc (-r) r ↔ u ∈ Icc (-1:ℝ) 1 := by
  rw [mem_Icc,mem_Icc]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨le_of_mul_le_mul_left (by linarith only [h₁]) hr,
      le_of_mul_le_mul_left (by linarith only [h₂]) hr⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left h₁ hr.le],
      by linarith only [mul_le_mul_of_nonneg_left h₂ hr.le]⟩

private theorem boundary_scale {r : ℝ} (hr : 0 < r) (u a : ℝ) :
    (r*u,a) ∈ boundary r ↔ (u,a) ∈ boundary 1 := by
  have h₁ : r*u = -r ↔ u = -1 := by
    rw [show -r = r*(-1) by ring,mul_right_inj' hr.ne']
  have h₂ : r*u = r ↔ u = 1 := by
    nth_rw 2 [← mul_one r]
    rw [mul_right_inj' hr.ne']
  simp only [UniqueCFT.Geometry.Pulse.boundary,mem_union,mem_prod,interval_scale hr,mem_insert_iff,mem_singleton_iff,h₁,h₂]

private theorem outside_scale (s : ℝ) (i : Bool) (p : Point) :
    outside (exp s) i (exp s • p) ↔ outside 1 i p := by
  have hr := exp_pos s
  refine and_congr ?_ (and_congr ?_ ⟨fun h u hu => ?_,fun h u hu => ?_⟩)
  · change |exp s * p.2.2| < exp s ↔ _
    rw [abs_mul,abs_of_pos hr]
    exact mul_lt_iff_lt_one_right hr
  · change width (exp s) (exp s * p.2.2) < orient i (exp s * p.2.1) ↔ _
    rw [width_scale hr,orient_scale]
    exact mul_lt_mul_iff_right₀ hr
  · have hh := h (exp s*u) ((interval_scale hr u).mpr hu)
    rwa [rim_scale hr,Scale.spacelike_iff] at hh
  · have hu' : exp s*(u/exp s) = u := mul_div_cancel₀ _ hr.ne'
    rw [← hu',rim_scale hr,Scale.spacelike_iff]
    exact h _ ((interval_scale hr _).mp (hu'.symm ▸ hu))

/-- One unit arm becomes the arm of the physical radius. -/
theorem constant_arm (s L w : ℝ) (i : Bool) :
    exp s • constantArm 1 L w i = constantArm (exp s) (exp s*L) (w/exp s) i := by
  have hr := exp_pos s
  have hraw : exp s • rawArm 1 L i (fun a => w*a) (fun a => w*a^2) =
      rawArm (exp s) (exp s*L) i (fun a => w/exp s*a) (fun a => w/exp s*a^2) := by
    ext p
    obtain ⟨p,rfl⟩ := (MulAction.surjective₀ hr.ne' : Function.Surjective (exp s • · : Point → Point)) p
    rw [smul_mem_smul_set_iff₀ hr.ne']
    refine and_congr (outside_scale s i p).symm (and_congr ?_ ?_)
    · change _ ↔ orient i (exp s*p.2.1) <
        width (exp s) (exp s*p.2.2) + exp s*L + w/exp s*(exp s*L)*(exp s*p.2.2)
      rw [orient_scale,width_scale hr,show exp s*width 1 p.2.2 + exp s*L +
        w/exp s*(exp s*L)*(exp s*p.2.2) = exp s*(width 1 p.2.2+L+w*L*p.2.2) by field_simp]
      exact (mul_lt_mul_iff_right₀ hr).symm
    · have hcap (u a : ℝ) : cap (exp s) i (a*(exp s*L)) (w/exp s*(a*(exp s*L)))
          (w/exp s*(a*(exp s*L))^2) (exp s*u) =
          exp s • cap 1 i (a*L) (w*(a*L)) (w*(a*L)^2) u := by
        rw [← cap_scale hr]
        congr 1 <;> field_simp
      constructor
      · rintro h ⟨u,a⟩ hz
        have hu : exp s*(u/exp s) = u := mul_div_cancel₀ _ hr.ne'
        dsimp only at hz ⊢
        rw [← hu] at hz ⊢
        rw [hcap,Scale.spacelike_iff]
        exact h (_,a) ((boundary_scale hr _ a).mp hz)
      · rintro h ⟨u,a⟩ hz
        have hh := h (exp s*u,a) ((boundary_scale hr u a).mpr hz)
        dsimp only at hh
        rwa [hcap,Scale.spacelike_iff] at hh
  rw [constantArm,constantArm,arm,arm,← interior_smul₀ hr.ne',hraw]

theorem unit_disk (s : ℝ) : exp s • disk 1 = disk (exp s) := by
  have hr := exp_pos s
  have hb : (fun z : ℂ => exp s • z) ⁻¹' Metric.ball 0 (exp s) = Metric.ball 0 1 := by
    ext z
    rw [mem_preimage,mem_ball_zero_iff,mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_lt_iff_lt_one_right hr
  have he := develop_image_preimage hr.ne' (Metric.ball (0:ℂ) (exp s))
  rw [hb,develop_ball,develop_ball] at he
  exact he

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {s : ℝ}

/-- Undo the choice of radius in the disk rate. -/
theorem opening_of_unit (h : OpeningRate (Scale.ground G s) 1)
    (ht : ∀ L : ℝ, 0 < L → ∀ w : ℝ, exp s * |w| < 1 → ∀ i,
      Nonempty (CompactTests G.net (constantArm (exp s) L w i))) : OpeningRate G (exp s) := by
  have hr := exp_pos s
  intro L hL
  obtain ⟨k,hk,hl,hi,_⟩ := h (L/exp s) (div_pos hL hr)
  have hk' (j : ℕ) : 0 < k j/exp s ∧ |k j/exp s| * exp s < 1 := by
    refine ⟨div_pos (hk j).1 hr,?_⟩
    rw [abs_div,abs_of_pos hr,div_mul_cancel₀ _ hr.ne']
    simpa only [mul_one] using (hk j).2
  refine ⟨fun j => k j/exp s,hk',?_,?_,fun j => ht L hL _ ((mul_comm _ _).trans_lt (hk' j).2)⟩
  · simpa only [inv_one,one_div] using hl.div_const (exp s)
  · refine hi.congr fun j => ?_
    have ha (i : Bool) : (Scale.units G.net s).alg (constantArm 1 (L/exp s) (k j) i) =
        G.net.alg (constantArm (exp s) L (k j/exp s) i) := by
      rw [Scale.alg,constant_arm,mul_div_cancel₀ _ hr.ne']
    have hd : (Scale.units G.net s).alg (disk 1) = G.net.alg (disk (exp s)) := by
      rw [Scale.alg,unit_disk]
    have hf := ha false
    have hv := ha true
    unfold constantArm at hf hv
    change (UniqueCFT.Entropy.PulseWord.Algebra.spatialGain G.vacuum).cut.info
      ((Scale.units G.net s).alg _)
      ((Scale.units G.net s).alg _) ((Scale.units G.net s).alg _) = _
    rw [hf,hv,hd]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Ray
