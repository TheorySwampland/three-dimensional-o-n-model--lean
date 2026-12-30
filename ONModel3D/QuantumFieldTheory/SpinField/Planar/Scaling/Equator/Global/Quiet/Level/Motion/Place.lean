module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Rescale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Kinematics
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Diamond
import UniqueCFT.Analysis.Modular.Complement
import UniqueCFT.Conformal.Modular.Table.Translation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! The double cone over a disk of the physical net carries a copy of the unit
diamond of the magnetic field in a suitable unit of length. The only input
from the energy of the physical net is the phase of the later fields for the
past cone of height one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom Filter Set
open Critical.Reconstruction (timeMirror timeMirror_apply)
open Projection (Inside Pulses leg exterior phaseFactor)
open Projection.Entire (System)
open Projection.Gevrey (windows)
open Projection.Inversion (region future plane)
open Rigid.Special.Axis
open Rigid.Special.Axis.MagneticNet (LocalEmbedding ground net)
open Rigid.Special.Axis.Margin
open Rigid.Special.Axis.Vacuum (network)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion ClosedSubmodule
open UniqueCFT.Geometry.Wedge
open scoped InnerProductSpace ComplexConjugate Topology

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The algebra of the double cone over the disk of radius s. -/
def double (G : Ground H) (s : ℝ) : VonNeumannAlgebra H := G.net.alg (wedgeCoordinates '' cone s)

/-- The real local space of the double cone. -/
def real (G : Ground H) (s : ℝ) : ClosedSubmodule ℝ H := network G (wedgeCoordinates '' cone s)

theorem cone_null {s : ℝ} {p : Point} (hp : p ∈ wedgeCoordinates '' cone s) :
    p.1 < s ∧ p.2.2 < s := by
  obtain ⟨x,hx,rfl⟩ := hp
  change |x 0| + ‖plane x‖ < s at hx
  have h₁ : |x 1| ≤ ‖plane x‖ := abs_le_of_sq_le_sq (by
    rw [plane_square]
    exact le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg _)
  change x 1 - x 0 < s ∧ x 1 + x 0 < s
  exact ⟨by linarith only [hx,h₁,le_abs_self (x 1),neg_abs_le (x 0)],
    by linarith only [hx,h₁,le_abs_self (x 1),le_abs_self (x 0)]⟩

theorem double_standard (G : Ground H) {s : ℝ} (hs : 0 < s) : StandardAt (double G s) G.vacuum := by
  refine ⟨G.cyclic _ (image_open (cone_open s)) ⟨_,0,?_,rfl⟩,
    far_cyclic G (image_open (cone_open s)) fun p hp => cone_null hp⟩
  change |(0 : Point 2) 0| + ‖plane 0‖ < s
  rw [show plane 0 = 0 from rfl]
  simpa using hs

variable {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    (S : System A (windows (5/4))) (hl : A.IsLocal) (hw : A.Represents W) (hW : IsWightmanMultiplet W)
    {G : Ground H} {J : E →ₗᵢ[ℂ] H} (h : LocalEmbedding (ground S hl hw hW) G J)

include h

/-- Fields at spacelike distance, the rim included, lie in the complement. -/
theorem outside_mem {s : ℝ} (hs : 0 < s) (a : Fin 2) {f : RealTest} (hc : HasCompactSupport ⇑f)
    (hf : ∀ x ∈ tsupport ⇑f, s + |x 0| ≤ ‖plane x‖) : J (leg A a f) ∈ (real G s).symplComp := by
  let r (n : ℕ) : ℝ := s * (1 - 1/((n:ℝ)+1))
  have hr (n : ℕ) : r n < s := by
    have hn : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
    exact mul_lt_of_lt_one_right hs (by linarith only [hn])
  have hl' : Tendsto r atTop (𝓝 s) := by
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
    simpa only [sub_zero,mul_one] using ht.const_mul s
  have hcov : Rigid.Covers (wedgeCoordinates '' cone s) fun n => wedgeCoordinates '' cone (r n) := by
    rintro _ ⟨x,hx,rfl⟩
    change |x 0| + ‖plane x‖ < s at hx
    let m := (|x 0| + ‖plane x‖ + s)/2
    refine ⟨wedgeCoordinates '' cone m,image_open (cone_open m),⟨x,?_,rfl⟩,?_⟩
    · change |x 0| + ‖plane x‖ < m
      unfold m
      linarith only [hx]
    · filter_upwards [hl'.eventually_const_lt (show m < s by unfold m; linarith only [hx])] with n hn
      exact image_mono fun y (hy : _ < m) => hy.trans hn
  refine mem_symplComp_iff.mpr fun y hy => ?_
  obtain ⟨Y,hY,ht⟩ := Vacuum.inside G (image_open (cone_open s)) hcov y hy
  have hz (n : ℕ) : (⟪Y n,J (leg A a f)⟫_ℂ).im = 0 := by
    have ho := image_open (outer_open (r n))
    have hm := embed_leg S hl hw hW h ho a (f := f) ⟨hc,fun x hx => ⟨x,
      (add_lt_add_left (hr n) _).trans_le (hf x hx),rfl⟩⟩
    have hap := G.locality _ _ (image_open (cone_open (r n))) ho fun p hp q hq => cone_apart _ hp hq
    exact mem_symplComp_iff.mp (commutant_le _ _ (localSpace_mono hap _ hm)) _ (hY n)
  exact tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp (ht.inner tendsto_const_nhds))
    (tendsto_const_nhds.congr fun n => (hz n).symm)

variable {Δ : ℝ} {T : Translation H}
    (hp : ∀ a f, Inside future f → phaseFactor Δ • J (leg A a f) ∈
      (network G (wedgeCoordinates '' Transfer.past 1)).symplComp)
    (hc : T.Covariant G.net.alg) (hv : ∀ s, T.op (ofSpaceTime s 0 0) G.vacuum = G.vacuum)
    (hT : ∀ s x, J ((Transfer.translation S.regular S.adjoint hw hW).op (ofSpaceTime s 0 0) x) =
      T.op (ofSpaceTime s 0 0) (J x))

omit h in
include hp hc hv hT in
/-- Fields later than a double cone, with their phase, lie in its complement. -/
theorem later_mem (s : ℝ) (a : Fin 2) {f : RealTest} (hf : Inside (later s) f) :
    phaseFactor Δ • J (leg A a f) ∈ (real G s).symplComp := by
  let b := ofSpaceTime (1-s) 0 0
  let v := wedgeCoordinates.symm b
  have hv₀ : v 0 = 1-s ∧ plane v = 0 := by
    have he : v = ![1-s,0,0] := by
      apply wedgeCoordinates.injective
      rw [ContinuousLinearEquiv.apply_symm_apply,wedgeCoordinates_apply]
      rfl
    rw [he]
    refine ⟨rfl,?_⟩
    ext i
    fin_cases i <;> rfl
  have hplane (x : Point 2) : plane (x + v) = plane x := by
    rw [show plane (x + v) = plane x + plane v from rfl,hv₀.2,add_zero]
  let g := Transfer.shiftRealTest b f
  have hg : Inside future g := by
    have hi : Inside (wedgeCoordinates ⁻¹' (wedgeCoordinates '' future)) g := by
      refine Transfer.shiftRealTest_inside b ⟨hf.1,fun x hx => ?_⟩
      refine ⟨x + v,?_,by rw [map_add,ContinuousLinearEquiv.apply_symm_apply]⟩
      have hh : s + ‖plane x‖ < x 0 := hf.2 hx
      change 1 + ‖plane (x + v)‖ < x 0 + v 0
      rw [hplane,hv₀.1]
      linarith only [hh]
    rwa [image_preimage] at hi
  have hm := hp a g hg
  have he : J (leg A a g) = T.op b (J (leg A a f)) := by
    rw [← hT]
    refine congrArg J ?_
    exact (Transfer.translation_word S.regular S.adjoint hw hW b [(a,JointField.complexify f)]).symm
  refine mem_symplComp_iff.mpr fun y hy => ?_
  let U := UniqueCFT.Modular.Table.translation T b
  have hU : U G.vacuum = G.vacuum := hv _
  have hy' : U y ∈ network G (wedgeCoordinates '' Transfer.past 1) := by
    have hh := (localSpace_covariant U (double G s) G.vacuum y).mp hy
    rw [hU,double,UniqueCFT.Modular.Table.translate_eq hc] at hh
    refine localSpace_mono (G.net.mono ?_) _ hh
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨x + v,?_,by rw [map_add,ContinuousLinearEquiv.apply_symm_apply]⟩
    have hh : |x 0| + ‖plane x‖ < s := hx
    change ‖plane (x + v)‖ < 1 - (x 0 + v 0)
    rw [hplane,hv₀.1]
    linarith only [hh,le_abs_self (x 0)]
  have hz := mem_symplComp_iff.mp hm _ hy'
  rw [he] at hz
  rw [← U.inner_map_map,map_smul]
  exact hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk
