module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Boost.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Translate
public import UniqueCFT.Entropy.Notch.Level
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Boost.Bounded
import Mathlib.Tactic.Linarith

/-! An initial open patch in the exterior is controlled by translating
the source into the axial wedge. Its modular group preserves that wedge.
Its modular conjugation takes the wedge to its commutant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Set Metric
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Modular.Table (translation translate_eq)
open UniqueCFT.Geometry.Pulse (plane continuous_plane develop bounded_develop)
open UniqueCFT.Entropy.Notch (Compatible)
open UniqueCFT.Entropy.PulseWord.Algebra (anti)

private theorem far_points (a : Point) (d : ℝ) :
    (∃ y ∈ (closedBall (0 : ℂ) d)ᶜ, plane y + a ∈ region 0) ∧
      ∃ y ∈ (closedBall (0 : ℂ) d)ᶜ, plane y + a ∈ opposite 0 := by
  obtain ⟨c,hc⟩ := exists_gt (max d (max |a.1| |a.2.2|))
  have hd := (le_max_left _ _).trans_lt hc
  have hb := (le_max_right _ _).trans_lt hc
  have h₁ := abs_lt.mp ((le_max_left _ _).trans_lt hb)
  have h₂ := abs_lt.mp ((le_max_right _ _).trans_lt hb)
  have hfar (y : ℂ) (hy : c ≤ |y.im|) : y ∈ (closedBall (0 : ℂ) d)ᶜ := by
    simpa only [mem_compl_iff,mem_closedBall,dist_zero_right,not_le] using
      (hd.trans_le (hy.trans (Complex.abs_im_le_norm y)))
  constructor
  · refine ⟨⟨0,c⟩,hfar _ (le_abs_self c),?_⟩
    rw [show (0 : Profile) = const 0 from rfl,region_const]
    change 0 < c + a.1 ∧ 0 < c + a.2.2
    constructor <;> linarith
  · refine ⟨⟨0,-c⟩,hfar _ (by simpa only [abs_neg] using le_abs_self c),?_⟩
    rw [opposite,neg_zero,show (0 : Profile) = const 0 from rfl,mem_preimage,region_const]
    change 0 < -(-c + a.1) ∧ 0 < -(-c + a.2.2)
    constructor <;> linarith

private theorem preimage_bounded {f g : Point → Point} (hi : Function.LeftInverse g f)
    (hg : Continuous g) (d : ℝ) : Bornology.IsBounded (f ⁻¹' develop (ball 0 d)) := by
  refine ((bounded_develop (Metric.isBounded_ball (x := (0 : ℂ)) (r := d))).isCompact_closure.image
    hg).isBounded.subset ?_
  intro x hx
  exact ⟨f x,subset_closure hx,hi x⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {G : Ground H} {T : Translation H}
    (hc : Compatible M G.net) (ht : T.Covariant G.net.alg)

include ht in
private theorem shift_inside {O : Set Point} (hO : Bornology.IsBounded O) :
    ∃ a, conjugate (translation T a) (G.net.alg O) ≤ G.net.cut 0 := by
  obtain ⟨t,hs⟩ := LocalEmbedding.exists_right_translate hO
  refine ⟨(t,0,t),?_⟩
  rw [translate_eq ht]
  exact G.net.mono hs

include hc ht

private theorem start {O : Set Point} {L : VonNeumannAlgebra H} {a : Point} {d : ℝ}
    (ho : IsOpen O) (hy : ∃ y ∈ (closedBall (0 : ℂ) d)ᶜ, plane y + a ∈ O)
    (h : G.net.alg O ≤ (conjugate (translation T a) L).commutant) :
    ∃ A : Set ℂ, IsOpen A ∧ (A ∩ (closedBall 0 d)ᶜ).Nonempty ∧ M A ≤ L.commutant := by
  let W := (fun x : Point => x + a) ⁻¹' O
  let A := plane ⁻¹' W
  have hw : IsOpen W := ho.preimage (continuous_id.add continuous_const)
  have ha : IsOpen A := hw.preimage continuous_plane
  obtain ⟨y,hy,hy'⟩ := hy
  refine ⟨A,ha,⟨y,hy',hy⟩,?_⟩
  have hm := hc ha hw (image_preimage_subset plane W)
  have he : conjugate (translation T a) (M A) ≤ (conjugate (translation T a) L).commutant := by
    refine (conjugate_mono _ hm).trans (le_trans ?_ h)
    rw [translate_eq ht]
    exact G.net.mono (image_preimage_subset _ _)
  rw [conjugate_commutant,conjugate_le,conjugate_inv] at he
  exact he

theorem boost_start {r : ℝ} (hr : 0 < r) (d : ℝ)
    (hb : ∀ p x, boostAt G.vacuum (G.net.cut 0) r (T.op p x) =
      T.op (boost r p) (boostAt G.vacuum (G.net.cut 0) r x)) :
    ∃ A : Set ℂ, IsOpen A ∧ (A ∩ (closedBall 0 d)ᶜ).Nonempty ∧
      M A ≤ (conjugate (boostAt G.vacuum (G.net.cut 0) r)
        (G.net.alg (boost r ⁻¹' develop (ball 0 d)))).commutant := by
  obtain ⟨a,ha⟩ := shift_inside ht
    (preimage_bounded (f := boost r) (g := boost r⁻¹) (boost_inv hr) (continuous_boost _) d)
  let B := boostAt G.vacuum (G.net.cut 0) r
  have hb' : B * translation T a = translation T (boost r a) * B := by
    ext x
    exact hb a x
  refine start hc ht (isOpen_opposite 0) (far_points (boost r a) d).2 ?_
  refine (G.locality.opposite_le 0).trans (anti ?_)
  rw [← conjugate_mul,← hb',conjugate_mul]
  have he : conjugate B (G.net.cut 0) = G.net.cut 0 := by
    rw [show B = _ from boostAt_eq G.base r,automorphism G.base.1 G.base.2]
  exact (conjugate_mono B ha).trans_eq he

theorem mirror_start (d : ℝ)
    (hm : ∀ p x, (mirror G.base).act (T.op p x) = T.op (reflect p) ((mirror G.base).act x)) :
    ∃ A : Set ℂ, IsOpen A ∧ (A ∩ (closedBall 0 d)ᶜ).Nonempty ∧
      M A ≤ ((mirror G.base).image (G.net.alg (reflect ⁻¹' develop (ball 0 d)))).commutant := by
  let C := mirror G.base
  let O := reflect ⁻¹' develop (ball 0 d)
  obtain ⟨a,ha⟩ := shift_inside ht
    (preimage_bounded (f := reflect) (g := reflect) UniqueCFT.Geometry.Pulse.reflect_twice
      UniqueCFT.Geometry.Pulse.continuous_reflect d)
  have hC : C.image (G.net.cut 0) = (G.net.cut 0).commutant :=
    conjugation_image G.base.1 G.base.2
  have hn (p : Point) : reflect (-p) = -reflect p := by simp [reflect]
  have he : conjugate (translation T (reflect a)) (C.image (G.net.alg O)) ≤
      (G.net.cut 0).commutant := by
    rw [← hC]
    intro X hX
    refine C.mem_image.mpr (ha (mem_conjugate.mpr ?_))
    have hact (b : Point) (Y : H →L[ℂ] H) :
        (translation T b).conjStarAlgEquiv.symm Y = T.act (-b) Y := by
      rw [Translation.act,neg_neg]
      rfl
    rw [mem_conjugate,C.mem_image,hact] at hX
    rw [hact]
    rwa [LocalEmbedding.push_act C reflect hn hm,hn,UniqueCFT.Geometry.Pulse.reflect_twice] at hX
  refine start hc ht (isOpen_region 0) (far_points (reflect a) d).1 ?_
  exact (G.net.cut 0).commutant_commutant.ge.trans (anti he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
