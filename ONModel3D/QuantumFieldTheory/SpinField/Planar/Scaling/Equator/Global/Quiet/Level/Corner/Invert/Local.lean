module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Geometry
public import UniqueCFT.Conformal.Spectrum.Horizontal
public import UniqueCFT.Entropy.WordConjugation
public import UniqueCFT.Geometry.Wedge.Conjugate
public import UniqueCFT.Geometry.Wedge.Flow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The conjugation of the unit disk reflects every open region of the plane.
It is enough to know its action on the operators that are invariant under the
symmetries of the net, near single points inside the disk. The dilations
carry this to all points, and the localization by invariant operators in the
exterior of a disk gives the full algebras. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner

open Metric Set
open UniqueCFT.Geometry.Wedge (Motion Flow conjugate mem_conjugate conjugate_mono conjugate_commutant)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation anti)
open UniqueCFT.GNS.Spectrum.Completion (Generated)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An operator fixed by all symmetries. -/
def Fixed (U : Subgroup (Motion H)) (X : H →L[ℂ] H) : Prop :=
  ∀ u : U, u.val.conjStarAlgEquiv X = X

/-- A planar net with dilations, the conjugation of its unit disk, and a
group of symmetries. -/
structure Concentric (N : Set ℂ → VonNeumannAlgebra H) (U : Subgroup (Motion H))
    (J : Conjugation H) (l : Flow (Motion H)) : Prop where
  generated : Generated N
  apart : ∀ {A B : Set ℂ}, IsOpen A → IsOpen B → Disjoint A B → N B ≤ (N A).commutant
  dilate : ∀ (t : ℝ) (A : Set ℂ), IsOpen A →
    conjugate (l t) (N A) = N ((fun z => Real.exp t • z) '' A)
  commute : ∀ (u : U) (t : ℝ) (x : H), u.val (l t x) = l t (u.val x)
  flip : ∀ (t : ℝ) (x : H), J.act (l t x) = l (-t) (J.act x)
  inside : J.image (N (ball 0 1)) = (N (ball 0 1)).commutant

/-- The first new field is the localization in the exterior of a disk. The last
field is the only statement on the conjugation away from the concentric disks,
and it only concerns invariant operators. -/
structure Reflects (N : Set ℂ → VonNeumannAlgebra H) (U : Subgroup (Motion H))
    (J : Conjugation H) (l : Flow (Motion H)) : Prop extends Concentric N U J l where
  localize : ∀ (w : ℂ) {r R : ℝ}, 0 < r → r < R → ∀ L : VonNeumannAlgebra H,
    (∃ A : Set ℂ, IsOpen A ∧ (A ∩ (closedBall w r)ᶜ).Nonempty ∧ N A ≤ L.commutant) →
    (∀ x ∈ (closedBall w r)ᶜ, ∃ B : Set ℂ, IsOpen B ∧ x ∈ B ∧ Bornology.IsBounded B ∧
      ∀ X ∈ N B, Fixed U X → X ∈ L.commutant) → L ≤ N (ball w R)
  fixed : ∀ x : ℂ, x ≠ 0 → ‖x‖ < 1 → ∀ ε > 0, ∃ ρ > 0, ∀ X ∈ N (ball x ρ), Fixed U X →
    J.push X ∈ N (ball (Corner.flip x) ε)

variable {N : Set ℂ → VonNeumannAlgebra H} {U : Subgroup (Motion H)}
    {J : Conjugation H} {l : Flow (Motion H)}

omit [CompleteSpace H] in
theorem flow_symm (l : Flow (Motion H)) (t : ℝ) (x : H) : (l t).symm x = l (-t) x := by
  rw [l.neg]
  rfl

theorem conjugate_mem {u : Motion H} {M : VonNeumannAlgebra H} {X : H →L[ℂ] H} (hX : X ∈ M) :
    u.conjStarAlgEquiv X ∈ conjugate u M := by
  rwa [mem_conjugate, StarAlgEquiv.symm_apply_apply]

namespace Concentric

variable (h : Concentric N U J l)
include h

theorem push_flow (t : ℝ) (X : H →L[ℂ] H) :
    J.push ((l t).conjStarAlgEquiv X) = (l (-t)).conjStarAlgEquiv (J.push X) := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [Conjugation.push_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, Conjugation.push_apply, h.flip, flow_symm,
    flow_symm, neg_neg, h.flip]

theorem image_flow (t : ℝ) (M : VonNeumannAlgebra H) :
    J.image (conjugate (l t) M) = conjugate (l (-t)) (J.image M) := by
  refine VonNeumannAlgebra.ext fun X => ?_
  have hs (s : ℝ) (Y : H →L[ℂ] H) : (l s).conjStarAlgEquiv.symm Y = (l (-s)).conjStarAlgEquiv Y := by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, flow_symm, neg_neg]
    change (l s).symm (Y (l s x)) = _
    rw [flow_symm]
  rw [J.mem_image, mem_conjugate, mem_conjugate, J.mem_image, hs, hs, neg_neg, h.push_flow]

theorem dilate_disk (t : ℝ) (x : ℂ) (ρ : ℝ) :
    conjugate (l t) (N (ball x ρ)) = N (ball (Real.exp t • x) (Real.exp t * ρ)) := by
  rw [h.dilate t _ isOpen_ball, dilate_ball]

/-- Concentric disks are exchanged with the commutants of their images. -/
theorem centred (t : ℝ) :
    J.image (N (ball 0 (Real.exp t))) = (N (ball 0 (Real.exp (-t)))).commutant := by
  have h₁ (s : ℝ) : N (ball 0 (Real.exp s)) = conjugate (l s) (N (ball 0 1)) := by
    rw [h.dilate_disk, smul_zero, mul_one]
  rw [h₁, h.image_flow, h.inside, h₁, conjugate_commutant]

end Concentric

namespace Reflects

variable (h : Reflects N U J l)
include h

/-- Invariant operators near any point other than the centre. -/
theorem fixed_all {x : ℂ} (hx : x ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ X ∈ N (ball x ρ), Fixed U X → J.push X ∈ N (ball (Corner.flip x) ε) := by
  obtain ⟨t,ht⟩ : ∃ t : ℝ, Real.exp t = ‖x‖ + 1 := ⟨Real.log (‖x‖ + 1),Real.exp_log (by positivity)⟩
  have hp := Real.exp_pos t
  have hi : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hx' : Real.exp (-t) • x ≠ 0 := smul_ne_zero (Real.exp_ne_zero _) hx
  have hl : ‖Real.exp (-t) • x‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, inv_mul_lt_one₀ hp, ht]
    linarith only
  obtain ⟨ρ,hρ,hf⟩ := h.fixed _ hx' hl (Real.exp t * ε) (by positivity)
  refine ⟨Real.exp t * ρ,by positivity,fun X hX hu => ?_⟩
  have h₁ : (l (-t)).conjStarAlgEquiv X ∈ N (ball (Real.exp (-t) • x) ρ) := by
    have h₂ := conjugate_mem (u := l (-t)) hX
    rwa [h.toConcentric.dilate_disk, ← mul_assoc, hi, one_mul] at h₂
  have h₃ : Fixed U ((l (-t)).conjStarAlgEquiv X) := by
    intro u
    have hu' (y : H) : u.val (X y) = X (u.val y) := by
      have h₄ := DFunLike.congr_fun (hu u) (u.val y)
      rwa [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_apply_apply] at h₄
    refine ContinuousLinearMap.ext fun y => ?_
    obtain ⟨z,rfl⟩ := u.val.surjective y
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      flow_symm, neg_neg, h.commute, hu', h.commute, flow_symm, neg_neg]
  have h₅ := conjugate_mem (u := l (-t)) (hf _ h₁ h₃)
  rw [h.toConcentric.dilate_disk, h.toConcentric.push_flow, neg_neg, flip_smul, smul_smul, ← mul_assoc, hi, one_mul,
    Real.exp_neg, inv_inv, ← Real.exp_neg, hi, one_smul] at h₅
  convert h₅ using 1
  refine ContinuousLinearMap.ext fun y => ?_
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    flow_symm, flow_symm, neg_neg]
  have h₆ (z : H) : l (-t) (l t z) = z := by
    rw [l.neg]
    exact (l t).symm_apply_apply z
  rw [h₆, h₆]

/-- A disk away from the centre is mapped into every larger copy of its image. -/
theorem image_ball {c : ℂ} {s R : ℝ} (hs : 0 < s) (hc : s < ‖c‖) (hR : s / (‖c‖ ^ 2 - s ^ 2) < R) :
    J.image (N (ball c s)) ≤ N (ball ((‖c‖ ^ 2 - s ^ 2)⁻¹ • c) R) := by
  have hk : 0 < ‖c‖ ^ 2 - s ^ 2 := by
    rw [sub_pos]
    exact pow_lt_pow_left₀ hc hs.le two_ne_zero
  have hmem (X : H →L[ℂ] H) (hX : ∀ Y ∈ N (ball c s), J.push X * Y = Y * J.push X) :
      X ∈ (J.image (N (ball c s))).commutant := by
    refine VonNeumannAlgebra.mem_commutant_iff.mpr fun Z hZ => ?_
    have h₁ := J.push_commute (hX _ (J.mem_image.mp hZ))
    rw [J.push_twice, J.push_twice] at h₁
    exact h₁.symm
  obtain ⟨t,ht⟩ : ∃ t : ℝ, Real.exp t = ‖c‖ + s :=
    ⟨Real.log (‖c‖ + s),Real.exp_log (add_pos (hs.trans hc) hs)⟩
  have hstart : N (ball 0 (Real.exp (-t))) ≤ (J.image (N (ball c s))).commutant := by
    have h₁ : J.image (N (ball c s)) ≤ (N (ball 0 (Real.exp (-t)))).commutant := by
      rw [← h.toConcentric.centred]
      refine J.image_mono (h.generated.mono fun z hz => ?_)
      rw [mem_ball_zero_iff, ht]
      have h₂ := mem_ball_iff_norm.mp hz
      have h₃ := norm_le_norm_add_norm_sub' z c
      linarith only [h₂,h₃]
    exact (VonNeumannAlgebra.commutant_commutant _).ge.trans (anti h₁)
  refine h.localize _ (div_pos hs hk) hR _ ⟨_,isOpen_ball,⟨0,mem_ball_self (Real.exp_pos _),?_⟩,hstart⟩
    fun x hx => ?_
  · rw [mem_compl_iff, mem_closedBall, dist_zero_left, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hk).le, inv_mul_eq_div, div_le_div_iff_of_pos_right hk, not_le]
    exact hc
  rcases eq_or_ne x 0 with rfl | hx₀
  · exact ⟨_,isOpen_ball,mem_ball_self (Real.exp_pos (-t)),isBounded_ball,fun X hX _ => hstart hX⟩
  have hy : Corner.flip x ∉ closedBall c s := by
    intro hy
    refine hx ?_
    have hlim : ∀ r ∈ Ioo s ‖c‖, dist x ((‖c‖ ^ 2 - r ^ 2)⁻¹ • c) < r / (‖c‖ ^ 2 - r ^ 2) := fun r hr =>
      mem_ball.mp ((flip_ball (hs.trans hr.1) hr.2).mp (mem_ball.mpr ((mem_closedBall.mp hy).trans_lt hr.1)))
    have hcont : ContinuousAt (fun r : ℝ => (‖c‖ ^ 2 - r ^ 2)⁻¹) s :=
      (show ContinuousAt (fun r : ℝ => ‖c‖ ^ 2 - r ^ 2) s by fun_prop).inv₀ hk.ne'
    have h₁ : Filter.Tendsto (fun r : ℝ => dist x ((‖c‖ ^ 2 - r ^ 2)⁻¹ • c)) (nhdsWithin s (Ioi s))
        (nhds (dist x ((‖c‖ ^ 2 - s ^ 2)⁻¹ • c))) :=
      (tendsto_const_nhds.dist (hcont.tendsto.smul_const c)).mono_left nhdsWithin_le_nhds
    have h₂ : Filter.Tendsto (fun r : ℝ => r / (‖c‖ ^ 2 - r ^ 2)) (nhdsWithin s (Ioi s))
        (nhds (s / (‖c‖ ^ 2 - s ^ 2))) :=
      (Filter.tendsto_id.mul hcont.tendsto).mono_left nhdsWithin_le_nhds
    refine mem_closedBall.mpr (le_of_tendsto_of_tendsto h₁ h₂ ?_)
    filter_upwards [Ioo_mem_nhdsGT hc] with r hr
    exact (hlim r hr).le
  obtain ⟨ε,hε,hd⟩ := Metric.isOpen_iff.mp isClosed_closedBall.isOpen_compl _ hy
  obtain ⟨ρ,hρ,hf⟩ := h.fixed_all hx₀ hε
  refine ⟨_,isOpen_ball,mem_ball_self hρ,isBounded_ball,fun X hX hu => hmem X fun Y hY => ?_⟩
  have h₁ := h.apart isOpen_ball isOpen_ball (A := ball c s) (B := ball (Corner.flip x) ε)
    (disjoint_left.mpr fun z hz hz' => hd hz' (ball_subset_closedBall hz)) (hf X hX hu)
  exact (VonNeumannAlgebra.mem_commutant_iff.mp h₁ Y hY).symm

/-- The conjugation of the unit disk reflects every open region that does not
contain the centre. -/
theorem image_open {A : Set ℂ} (hA : IsOpen A) (h₀ : 0 ∉ A) :
    J.image (N A) = N (Corner.flip ⁻¹' A) := by
  have hF := isOpen_flip hA h₀
  have hne {x : ℂ} (hx : x ∈ Corner.flip ⁻¹' A) : x ≠ 0 := by
    rintro rfl
    exact h₀ (by rwa [mem_preimage, flip_zero] at hx)
  have cover {B C : Set ℂ} (hB : IsOpen B) (hC : IsOpen C) (hb : 0 ∉ B)
      (hBC : ∀ x ∈ B, Corner.flip x ∈ C) : N B ≤ J.image (N C) := by
    refine h.generated.generate _ _ hB fun x hx => ?_
    have hx₀ : x ≠ 0 := fun he => hb (he ▸ hx)
    obtain ⟨s,R,hs,hsx,hR,hsub⟩ := exists_flip_ball hx₀ hC (hBC x hx)
    refine ⟨_,isOpen_ball,mem_ball_self hs,?_⟩
    have h₁ := J.image_mono ((h.image_ball hs hsx hR).trans (h.generated.mono hsub))
    rwa [J.image_twice] at h₁
  refine le_antisymm ?_ (cover hF hA (fun hx => hne hx rfl) fun x hx => hx)
  have h₁ := J.image_mono (cover hA hF h₀ fun x hx => by rwa [mem_preimage, flip_twice])
  rwa [J.image_twice] at h₁

end Reflects
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner
