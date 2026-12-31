module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Ward.Circle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Local
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A positive linear functional on compact magnetic windows,
dominated by a constant times volume, extends to the full real
L¹ space with the same bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Mean

open Critical Filter MeasureTheory Real Set
open Collision (Window)
open QFTInfra.Foundation (Point)
open Projection (localTests)
open scoped ContDiff Topology

abbrev Test := ↥(localTests univ)
abbrev Space := Lp ℝ 1 (volume : Measure (Point 2))
abbrev Functional := Space →L[ℝ] ℝ

def compact (f : RealTest) (hf : HasCompactSupport ⇑f) : Test := ⟨f,hf,subset_univ _⟩

theorem integrable (f : Test) : Integrable ⇑f.val :=
  f.val.continuous.integrable_of_hasCompactSupport f.property.1

def embed : Test →ₗ[ℝ] Space where
  toFun f := (integrable f).toL1 _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem norm_eq {f : Point 2 → ℝ} (hf : Integrable f) :
    ‖hf.toL1 f‖ = ∫ x, |f x| := by
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toL1] with x hx
  rw [hx,Real.norm_eq_abs]

theorem cutoff (f : Test) :
    ∃ g : Test, (∀ x, g.val x ∈ Icc (0:ℝ) 1) ∧ ∀ x, f.val x ≠ 0 → g.val x = 1 := by
  obtain ⟨a,ha⟩ := (show IsCompact (tsupport ⇑f.val) from f.property.1).bddAbove_image
    (Sphere.smooth_radius.continuous.continuousOn)
  obtain ⟨n,hn⟩ := exists_nat_gt a
  refine ⟨compact (Sphere.round 0 n) (Ward.Round.round_compact _ _),fun x => ?_,fun x hx => ?_⟩
  · change Sphere.round 0 n x ∈ _
    rw [Sphere.round_apply,Sphere.weight,neg_zero,rpow_zero,one_mul]
    exact ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
  have hb : Critical.Interaction.radius x ^ 2 ≤ a := ha ⟨_,subset_tsupport _ hx,rfl⟩
  change Sphere.round 0 n x = _
  rw [Sphere.round_apply,Sphere.weight,neg_zero,rpow_zero,one_mul,
    smoothTransition.one_of_one_le (by linarith only [hn,hb])]

theorem dominate (f g : Test) (hg : ∀ x, g.val x ∈ Icc (0:ℝ) 1)
    (he : ∀ x, f.val x ≠ 0 → g.val x = 1) {s : ℝ} (hs : 0 < s) :
    ∃ a : Test, ∀ x, |f.val x| ≤ a.val x ∧ a.val x ≤ |f.val x| + s*g.val x := by
  let F := fun x => √(f.val x ^ 2 + s^2)
  have hF : ContDiff ℝ ∞ F :=
    (((f.val.smooth ⊤).pow 2).add contDiff_const).sqrt (fun _ => by positivity)
  have h : HasCompactSupport (fun x => g.val x * F x) := g.property.1.mul_right
  refine ⟨compact (h.toSchwartzMap (((g.val.smooth ⊤).mul hF))) h,fun x => ?_⟩
  change |f.val x| ≤ g.val x * F x ∧ g.val x * F x ≤ |f.val x| + s*g.val x
  by_cases hx : f.val x = 0
  · rw [show F x = s by rw [show F x = √(f.val x ^ 2 + s^2) from rfl,hx,zero_pow (by decide),
      zero_add,sqrt_sq hs.le],hx,abs_zero,zero_add,mul_comm]
    exact ⟨mul_nonneg hs.le (hg x).1,le_rfl⟩
  rw [he x hx,one_mul,mul_one]
  refine ⟨le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _)),
    sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
  rw [add_sq,sq_abs]
  linarith only [mul_nonneg (mul_nonneg zero_le_two (abs_nonneg (f.val x))) hs.le]

variable {B : ℝ} {L : Test →ₗ[ℝ] ℝ}

def Bounded (L : Test →ₗ[ℝ] ℝ) (B : ℝ) : Prop :=
  ∀ f : Test, (∀ x, 0 ≤ f.val x) → 0 ≤ L f ∧ L f ≤ B * ∫ x, f.val x

theorem Bounded.norm (h : Bounded L B) (hB : 0 ≤ B) (f : Test) :
    ‖L f‖ ≤ B * ‖embed f‖ := by
  obtain ⟨g,hg,he⟩ := cutoff f
  change ‖L f‖ ≤ B * ‖(integrable f).toL1 _‖
  rw [Real.norm_eq_abs,norm_eq]
  have ht : Tendsto (fun s : ℝ => B * ((∫ x, |f.val x|) + s * ∫ x, g.val x))
      (𝓝[>] 0) (𝓝 (B * ∫ x, |f.val x|)) := by
    have hs : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul,add_zero] using ((hs.mul_const (∫ x, g.val x)).const_add
      (∫ x, |f.val x|)).const_mul B
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  obtain ⟨a,ha⟩ := dominate f g hg he hs
  have h₁ := (h (a-f) (fun x => sub_nonneg.mpr ((le_abs_self _).trans (ha x).1))).1
  have h₂ := (h (a+f) (fun x => by
    change 0 ≤ a.val x + f.val x
    linarith only [(abs_le.mp (ha x).1).1])).1
  rw [map_sub] at h₁
  rw [map_add] at h₂
  refine (abs_le.mpr ⟨by linarith only [h₂],sub_nonneg.mp h₁⟩).trans
    ((h a (fun x => (abs_nonneg _).trans (ha x).1)).2.trans (mul_le_mul_of_nonneg_left ?_ hB))
  rw [← integral_const_mul,← integral_add (integrable f).abs ((integrable g).const_mul _)]
  exact integral_mono (integrable a) ((integrable f).abs.add ((integrable g).const_mul _))
    (fun x => (ha x).2)

theorem extend (h : Bounded L B) (hB : 0 ≤ B) :
    ∃ φ : Functional, ‖φ‖ ≤ B ∧ ∀ f : Test, φ (embed f) = L f := by
  have hk : LinearMap.ker embed ≤ LinearMap.ker L := by
    intro f hf
    have hz := LinearMap.mem_ker.mp hf
    exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp
      (by simpa only [hz,norm_zero,mul_zero] using h.norm hB f))
  let g : LinearMap.range embed →ₗ[ℝ] ℝ :=
    ((LinearMap.ker embed).liftQ L hk).comp embed.quotKerEquivRange.symm.toLinearMap
  have he (f : Test) (hp : embed f ∈ LinearMap.range embed) : g ⟨embed f,hp⟩ = L f := by
    change (LinearMap.ker embed).liftQ L hk (embed.quotKerEquivRange.symm ⟨embed f,hp⟩) = _
    rw [LinearMap.quotKerEquivRange_symm_apply_image,Submodule.mkQ_apply,Submodule.liftQ_apply]
  have hb (y : LinearMap.range embed) : ‖g y‖ ≤ B * ‖y‖ := by
    rcases y with ⟨z,⟨f,rfl⟩⟩
    exact (congrArg norm (he f (LinearMap.mem_range_self embed f))).trans_le (h.norm hB f)
  obtain ⟨φ,hφ,hφ'⟩ := exists_extension_norm_eq (LinearMap.range embed) (g.mkContinuous B hb)
  refine ⟨φ,hφ'.trans_le (g.mkContinuous_norm_le hB hb),fun f =>
    (hφ ⟨_,LinearMap.mem_range_self embed f⟩).trans (he f _)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Mean
end
