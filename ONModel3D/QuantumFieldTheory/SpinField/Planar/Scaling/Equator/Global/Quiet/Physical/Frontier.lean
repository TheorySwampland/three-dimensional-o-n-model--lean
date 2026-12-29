module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Price.Arc.Frame
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! A sweep enters the boundary of another sweep only through one
of its two end circles. The inner and outer circles are excluded by
the strict radial bounds of the first sweep. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Set Filter Metric Real
open scoped Topology
open UniqueCFT.Entropy.Sweep
open ArcLoop (Gap orbit projection region distance_sq)

def Facing (F G : Set ℂ) : Prop :=
  ∃ (p q : ℂ) (r : ℝ), 0 < r ∧ ∀ z ∈ F, z ∈ closure G → z ∉ G →
    z ∈ sphere p r ∪ sphere q r

variable {d r a b c e θ : ℝ} {z : ℂ} {F G : Set ℂ}

private theorem interior (hg : Gap d r) (hz : z ∈ region d r a b)
    (hθ : θ ∈ Ioo c e) (he : dist z (orbit d θ) = r)
    (hm : ∀ t ∈ Icc c e, r ≤ dist z (orbit d t)) : False := by
  have h₀ := distance_sq z d θ
  rw [he] at h₀
  have h₁ : 0 < 2*d := mul_pos two_pos hg.large
  have h₂ : IsLocalMax (projection z) θ := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
    have h := pow_le_pow_left₀ hg.pos.le (hm t (Ioo_subset_Icc_self ht)) 2
    rw [distance_sq] at h
    exact le_of_mul_le_mul_left (by linarith only [h,h₀]) h₁
  have hd : HasDerivAt (projection z) (z.re * -sin θ + z.im * cos θ) θ :=
    ((hasDerivAt_cos θ).const_mul z.re).add ((hasDerivAt_sin θ).const_mul z.im)
  have h₃ := h₂.hasDerivAt_eq_zero hd
  have h₄ : (projection z θ)^2 = ‖z‖^2 := by
    rw [projection,Complex.sq_norm,Complex.normSq_apply]
    linear_combination (z.re^2+z.im^2) * sin_sq_add_cos_sq θ -
      (z.re * -sin θ + z.im * cos θ) * h₃
  obtain ⟨hl,hu⟩ := Price.Arc.radial_bounds hg.large hz
  have h₅ : (‖z‖-d)^2 < r^2 :=
    sq_lt_sq' (by linarith only [hl]) (by linarith only [hu])
  have h₆ : 0 ≤ projection z θ := nonneg_of_mul_nonneg_right
    (by linarith only [h₀,sq_nonneg ‖z‖,sq_nonneg r,hg.spaced]) h₁
  rw [(sq_eq_sq₀ h₆ (norm_nonneg _)).mp h₄] at h₀
  linarith only [h₀,h₅]

theorem facing (hg : Gap d r) (a b c e : ℝ) :
    Facing (region d r a b) (region d r c e) := by
  refine ⟨orbit d c,orbit d e,r,hg.pos,fun z hz hcl hn => ?_⟩
  have hh (t : ℝ) (ht : t ∈ Icc c e) : r ≤ dist z (orbit d t) :=
    le_of_not_gt fun h => hn (ArcLoop.mem.mpr ⟨t,ht,h⟩)
  have hi : (Icc c e).Nonempty := by
    obtain ⟨w,hw,_⟩ := Metric.mem_closure_iff.mp hcl 1 one_pos
    obtain ⟨t,ht,_⟩ := ArcLoop.mem.mp hw
    exact ⟨t,ht⟩
  have hcont : Continuous (orbit d) := continuous_const.mul
    (continuous_subtypeVal.comp Circle.exp.continuous)
  obtain ⟨θ,hθ,hmin⟩ := isCompact_Icc.exists_isMinOn hi
    (f := fun t => dist z (orbit d t)) (continuous_const.dist hcont).continuousOn
  have he : dist z (orbit d θ) = r := by
    refine le_antisymm (le_of_not_gt fun h => ?_) (hh _ hθ)
    obtain ⟨w,hw,h'⟩ := Metric.mem_closure_iff.mp hcl _ (sub_pos.mpr h)
    obtain ⟨t,ht,ht'⟩ := ArcLoop.mem.mp hw
    exact (hmin ht).not_gt ((dist_triangle z w _).trans_lt (by linarith only [h',ht']))
  rcases hθ.1.eq_or_lt with h|hc
  · subst θ
    exact .inl (mem_sphere.mpr he)
  rcases hθ.2.eq_or_lt with h|he'
  · subst θ
    exact .inr (mem_sphere.mpr he)
  exact (interior hg hz ⟨hc,he'⟩ he hh).elim

theorem Facing.rotate (h : Facing F G) (a : Circle) :
    Facing (rotation a ⁻¹' F) (rotation a ⁻¹' G) := by
  obtain ⟨p,q,t,ht,h⟩ := h
  refine ⟨(rotation a).symm p,(rotation a).symm q,t,ht,fun z hz hcl hn => ?_⟩
  have hp := h _ hz ((rotation a).continuous.closure_preimage_subset G hcl) hn
  simpa only [mem_union,mem_sphere,← (rotation a).dist_map z ((rotation a).symm p),
    ← (rotation a).dist_map z ((rotation a).symm q),LinearIsometryEquiv.apply_symm_apply] using hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
end
