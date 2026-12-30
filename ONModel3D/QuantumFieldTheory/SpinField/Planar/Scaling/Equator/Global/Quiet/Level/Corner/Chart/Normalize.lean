module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Chart.Tube
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalize a circular edge by rotation and dilation. All radii above
a given positive lower bound have the same angular margins and a common
linear bound on the width of the new bands. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Chart

open Filter Metric Set
open Complex (I)
open UniqueCFT.Geometry.Pulse (above)
open scoped ComplexConjugate Topology

open Thin (slit Changes Straight)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Sweep (PlanarMap PlanarRigid)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (conjugate conjugate_mul)
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {S T : Set Circle} {D A B P Q Z : Set ℂ}
    {x y a b c ε R L h : ℝ}

variable {u : Circle}

def placePlane (R : ℝ) (u : Circle) (z : ℂ) : ℂ := R • rotation u z

theorem continuous_placePlane (R : ℝ) (u : Circle) : Continuous (placePlane R u) :=
  (continuous_const (y := R)).smul (rotation u).continuous

theorem placePlane_disk (hr : 0 < R) (u : Circle) :
    placePlane R u ⁻¹' ball 0 R = ball 0 1 := by
  ext z
  rw [mem_preimage,mem_ball_zero_iff,placePlane,norm_smul,Real.norm_of_nonneg hr.le,
    LinearIsometryEquiv.norm_map,mul_lt_iff_lt_one_right hr,mem_ball_zero_iff]

theorem placePlane_fringe (hl : 0 < L) (hr : L ≤ R)
    (hs : ∀ p : Circle, u*p ∈ S → p ∈ T) :
    placePlane R u ⁻¹' fringe R (c*h) S ⊆ fringe 1 (c/L*h) T := by
  intro z hz
  obtain ⟨w,hw,hz⟩ := hz
  let p := u⁻¹*w
  have hp : u*p = w := mul_inv_cancel_left _ _
  refine ⟨p,hs p (by rwa [hp]),?_⟩
  rw [one_smul,div_mul_eq_mul_div,lt_div_iff₀' hl]
  have hR := hl.trans_le hr
  change dist (R • rotation u z) (R • (w:ℂ)) < _ at hz
  rw [← hp,Circle.coe_mul,← rotation_apply,dist_smul₀,Real.norm_of_nonneg hR.le,
    (rotation u).isometry.dist_eq] at hz
  exact (mul_le_mul_of_nonneg_right hr dist_nonneg).trans_lt hz

theorem dist_rotate (u v p : Circle) : dist (u*p) (u*v) = dist p v := by
  change dist ((u*p : Circle):ℂ) ((u*v : Circle):ℂ) = _
  rw [Circle.coe_mul,Circle.coe_mul,Complex.dist_eq,← mul_sub,norm_mul,Circle.norm_coe,
    one_mul,← Complex.dist_eq]
  rfl

theorem placePlane_map {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
    (hr : 0 < R) (p : PlanarRigid Ω M) (s : PlanarMap Ω M M (fun z => R • z)) (u : Circle) :
    PlanarMap Ω M M (placePlane R u) := by
  obtain ⟨v,hv,he⟩ := PlanarRigid.rotate p u
  obtain ⟨w,hw,hh⟩ := s
  refine ⟨v*w,by simp only [LinearIsometryEquiv.coe_mul,Function.comp_apply,hv,hw],fun A ho hb => ?_⟩
  have hc : Continuous fun z : ℂ => R • z := (continuous_const (y := R)).smul continuous_id
  have hl : Bornology.IsBounded ((fun z : ℂ => R • z) ⁻¹' A) := by
    obtain ⟨K,hK⟩ := isBounded_iff_forall_norm_le.mp hb
    refine isBounded_iff_forall_norm_le.mpr ⟨K/R,fun z hz => ?_⟩
    have h := hK (R • z) hz
    rwa [norm_smul,Real.norm_of_nonneg hr.le,← le_div_iff₀' hr] at h
  rw [conjugate_mul,← hh _ ho hb,← he _ (ho.preimage hc) hl]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Chart
