module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Moment
import Mathlib.Tactic.Ring

/-! Marginal domination gives a two-sided first moment estimate.
Testing the transferred reading against itself then bounds its second
moment using only the first moment of the original reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield

open MeasureTheory hiding average
open StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Stress.Fixed.Gap.Pressure
open Twist (average)

variable {Ω : Finset Site} {W A B D F G : Reading ↥Ω}
    {S T O P I J : Finset ↥Ω} {k : ℝ}

structure Joint (W A B : Reading ↥Ω) (S T : Finset ↥Ω) (k : ℝ) : Prop where
  full : Ferro W
  left : Ferro A
  right : Ferro B
  bound : ∀ F G, Continuous F → Supported S F → Continuous G → Supported T G →
    |average W (F*G)| ≤ k * moment A F * moment B G

theorem joint (hd : Disjoint O P) (hA : Ferro A) (hB : Ferro B) (hD : Ferro D)
    (ha : Supported O A) (hb : Supported P B) (hd' : Supported (I ∪ J) D)
    (hS : S ⊆ O) (hT : T ⊆ P) (hI : I ⊆ O) (hJ : J ⊆ P)
    (hi : Disjoint (S ∪ T) (I ∪ J))
    (hp : Aligned A S I k) (hq : Aligned B T J k) :
    Joint (A*B*D) A B S T (k*k) := by
  have hw := (hA.mul hB).mul hD
  refine ⟨hw,hA,hB,?_⟩
  intro F G hF hf hG hg
  have hu := Sphere.Barrier.Angle.joint_bound (hA.mul hB) hD hi hd'
    (Sphere.Barrier.Angle.aligned_product hd hA hB ha hb hS hT hI hJ hp hq)
  have hh := Sphere.Barrier.Angle.product (hf.mono (show S ⊆ S ∪ T from Finset.subset_union_left))
    (hg.mono Finset.subset_union_right)
  refine (abs_average hw _).trans ((moment_le hw (hA.mul hB) hu (hF.mul hG) hh).trans_eq ?_)
  have h₁ : Supported O (fun z => |F z|) :=
    fun z y he => congrArg abs ((hf.mono hS) z y he)
  have h₂ : Supported P (fun z => |G z|) :=
    fun z y he => congrArg abs ((hg.mono hT) z y he)
  rw [moment,show (fun z => |(F*G) z|) = (fun z => |F z|) * (fun z => |G z|) from
      funext (fun z => abs_mul (F z) (G z)),
    Sphere.Barrier.Angle.independent hd hA hB ha hb hF.abs hG.abs h₁ h₂,← mul_assoc]
  rfl

namespace Joint

theorem first (h : Joint W A B S T k) (hF : Continuous F) (hf : Supported S F) :
    |average W F| ≤ k * moment A F := by
  have hm := h.bound F 1 hF hf continuous_const (fun _ _ _ => rfl)
  rwa [mul_one,moment_one h.right,mul_one] at hm

theorem last (h : Joint W A B S T k) (hG : Continuous G) (hg : Supported T G) :
    |average W G| ≤ k * moment B G := by
  have hm := h.bound 1 G continuous_const (fun _ _ _ => rfl) hG hg
  rwa [one_mul,moment_one h.left,mul_one] at hm

theorem terminal (h : Joint W A B S T k)
    (hF : Continuous F) (hf : Supported S F) (hG : Continuous G) (hg : Supported T G) :
    |covariance W F G| ≤ (k+k^2) * moment A F * moment B G := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add (h.bound _ _ hF hf hG hg) (mul_le_mul (h.first hF hf)
    (h.last hG hg) (abs_nonneg _) ((abs_nonneg _).trans (h.first hF hf)))).trans_eq (by ring)

theorem transport (h : Joint W A B S T k)
    (hF : Continuous F) (hf : Supported S F) :
    let L := Sphere.Barrier.Angle.transfer T W A B F
    average B (L*L) ≤ ((k+1) * moment A F)^2 := by
  intro L
  have hL : Continuous L := Sphere.Barrier.Angle.continuous_transfer T A h.full h.right hF
  have hl : Supported T L := Sphere.Barrier.Angle.supported_transfer T W A B F
  have hm : average B (L*L) ≤ (k+1) * moment A F * moment B L := by
    rw [show average B (L*L) = average W (F*L) - average A F * average B L from
      Sphere.Barrier.Angle.dual A h.full h.right hF hL hl]
    refine (le_abs_self _).trans ((abs_sub _ _).trans ?_)
    rw [abs_mul]
    exact (add_le_add (h.bound _ _ hF hf hL hl) (mul_le_mul (abs_average h.left F)
      (abs_average h.right L) (abs_nonneg _) (moment_nonneg h.left _))).trans_eq (by ring)
  have hp := Sphere.Barrier.Angle.square_nonneg h.right L
  rcases hp.eq_or_lt with he | he
  · exact he.symm.le.trans (sq_nonneg _)
  have h₂ := pow_le_pow_left₀ hp hm 2
  rw [mul_pow,sq (average B _)] at h₂
  exact le_of_mul_le_mul_right (h₂.trans (mul_le_mul_of_nonneg_left
    (moment_sq h.right hL) (sq_nonneg _))) he

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield
end
