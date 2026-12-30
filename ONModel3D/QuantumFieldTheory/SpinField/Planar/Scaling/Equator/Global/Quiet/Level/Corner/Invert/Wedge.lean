module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Pulse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Power
import UniqueCFT.Analysis.Modular.Exchange
import UniqueCFT.Entropy.WordTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The conjugation of the unit disk on magnetic lifts. A region W is at
spacelike distance from the centre, and its reflection is at spacelike distance
from a region Q. Then every lift of a magnetic operator of W is mapped into the
commutant of Q. The conjugation is only known on powers of single fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom Complex Set
open Disk (cone outer cone_open cone_apart point_outer cone_scale image_open image_preimage)
open Projection (Inside)
open Projection.Entire (System Letter)
open Projection.Gevrey (windows)
open Projection.Inversion (point point_interval twice point_smooth separation)
open Rigid.Special.Axis.Margin (wedgeCoordinates wedgeCoordinates_apply)
open Rigid.Special.Axis.MagneticNet
open UniqueCFT.Diamond (minkowski minkowski_diag_smul)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation anti)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Wedge
open scoped InnerProductSpace

section Geometry

theorem point_scale (c : ℝ) (x : Point 2) : point false (c • x) = c⁻¹ • point false x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [point]
  rw [point, point, minkowski_diag_smul, map_smul, smul_smul, smul_smul]
  congr 1
  rcases eq_or_ne (minkowski x x) 0 with h | h
  · simp [h]
  · field_simp

/-- The reflected point leaves the reflected double cone. -/
theorem point_leaves {s : ℝ} (hs : 0 < s) {x : Point 2} (hx : x ∈ cone s) (hm : minkowski x x < 0) :
    point false x ∈ outer s⁻¹ := by
  have h₁ : minkowski (s⁻¹ • x) (s⁻¹ • x) < 0 := by
    rw [minkowski_diag_smul]
    exact mul_neg_of_pos_of_neg (by positivity) hm
  have h₂ := point_outer ((cone_scale hs).mpr hx) h₁
  rw [point_scale, inv_inv] at h₂
  change 1 + |s * point false x 0| < ‖Projection.Inversion.plane (s • point false x)‖ at h₂
  rw [Disk.plane_smul, norm_smul, Real.norm_of_nonneg hs.le, abs_mul, abs_of_pos hs] at h₂
  change s⁻¹ + |point false x 0| < ‖Projection.Inversion.plane (point false x)‖
  have h₃ : s * (s⁻¹ + |point false x 0|) < s * ‖Projection.Inversion.plane (point false x)‖ := by
    rwa [mul_add, mul_inv_cancel₀ hs.ne']
  exact lt_of_mul_lt_mul_left h₃ hs.le

/-- The points whose reflection lies in an open set. -/
def reflected (U : Set (Point 2)) : Set (Point 2) := {x | minkowski x x < 0} ∩ point false ⁻¹' U

theorem reflected_open {U : Set (Point 2)} (hU : IsOpen U) : IsOpen (reflected U) := by
  have hc : Continuous fun x : Point 2 => minkowski x x := by unfold minkowski; fun_prop
  refine ContinuousOn.isOpen_inter_preimage (fun x hx => ?_) (isOpen_lt hc continuous_const) hU
  exact (point_smooth false (ne_of_lt hx)).continuousAt.continuousWithinAt

theorem point_negative {x : Point 2} (hx : minkowski x x < 0) :
    minkowski (point false x) (point false x) < 0 := by
  rw [point_interval]
  exact inv_lt_zero.mpr hx

theorem mem_reflected {U : Set (Point 2)} {x : Point 2} (hx : x ∈ U) (hm : minkowski x x < 0) :
    point false x ∈ reflected U :=
  ⟨point_negative hm,by rwa [mem_preimage, twice false hm.ne]⟩

end Geometry

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : JointField 2 E (Fin 2)} {V : JointDistribution 2 (Fin 2)}
    {S : System A (windows (5/4))} {hl : A.IsLocal} {hw : A.Represents V} {hV : IsWightmanMultiplet V}
    {G : Ground H} {J : E →ₗᵢ[ℂ] H} {C : Conjugation H} {l : Flow (Motion H)}

/-- The conjugation reflects all powers of one field at spacelike distance from
the centre. The double cone of radius s is reflected in the circle of radius s. -/
def Turns (A : JointField 2 E (Fin 2)) (J : E →ₗᵢ[ℂ] H) (C : Conjugation H) (l : Flow (Motion H)) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ (i : Fin 2) (f : RealTest), Inside (cone s) f →
    (∀ x ∈ tsupport ⇑f, minkowski x x < 0) → ∃ g : RealTest, HasCompactSupport ⇑g ∧
      tsupport ⇑g ⊆ (fun x => s ^ 2 • point false x) '' tsupport ⇑f ∧
      ∀ n, l (2 * Real.log s) (C.act (J (power A i f n).val)) = J (power A i g n).val

/-- The action of the dilations and of the conjugation on concentric regions. -/
structure Centred (G : Ground H) (C : Conjugation H) (l : Flow (Motion H)) : Prop where
  act : C.act G.vacuum = G.vacuum
  fixed : ∀ t, l t G.vacuum = G.vacuum
  dilate : ∀ (t : ℝ) (O : Set Point), IsOpen O →
    conjugate (l t) (G.net.alg O) = G.net.alg ((fun p => Real.exp t • p) '' O)
  disk : ∀ s : ℝ, 0 < s → C.image (G.net.alg (wedgeCoordinates '' cone s)) =
    (G.net.alg (wedgeCoordinates '' cone s⁻¹)).commutant

theorem wedge_commute (h : LocalEmbedding (ground S hl hw hV) G J) (ht : Turns A J C l)
    (hc : Centred G C l) {W Q : Set Point} (hWo : IsOpen W) (hQo : IsOpen Q)
    (hsep : Cyclic (G.net.alg W).commutant G.vacuum)
    (h₁ : ∀ x, wedgeCoordinates x ∈ W → minkowski x x < 0)
    (h₂ : ∀ x, wedgeCoordinates x ∈ W → ∀ q ∈ Q, spacelike (wedgeCoordinates (point false x)) q)
    {X : E →L[ℂ] E} {b : H →L[ℂ] H} (hX : X ∈ (net S).alg W) (hb : b ∈ G.net.alg W)
    (ha : ∀ x, b (J x) = J (X x)) : C.push b ∈ (G.net.alg Q).commutant := by
  have hΩ : J A.vacuum.val = G.vacuum := h.vacuum
  refine lift_mem_of_pulse h hWo hsep (C.image (G.net.alg Q).commutant) ?_ hX hb ha
  intro p hp t B hB hB₁ hB₂
  obtain ⟨s,hs,hsub⟩ : ∃ s : ℝ, 0 < s ∧ tsupport ⇑p.2.val ⊆ cone s := by
    have hk : IsCompact (tsupport ⇑p.2.val) := hp.1
    obtain ⟨m,hm⟩ := (hk.image ((continuous_apply 0).abs.add Disk.plane_continuous.norm)).bddAbove
    refine ⟨max m 0 + 1,by positivity,fun x hx => ?_⟩
    have h₃ : |x 0| + ‖Projection.Inversion.plane x‖ ≤ m := hm ⟨x,hx,rfl⟩
    exact (h₃.trans (le_max_left _ _)).trans_lt (lt_add_one _)
  have hneg (x : Point 2) (hx : x ∈ tsupport ⇑p.2.val) : minkowski x x < 0 := h₁ x (hp.2 hx)
  obtain ⟨g,hg,hgs,hgn⟩ := ht s hs p.1 p.2.val ⟨hp.1,hsub⟩ hneg
  let D := wedgeCoordinates ⁻¹' W ∩ cone s
  have hD : IsOpen D := (hWo.preimage wedgeCoordinates.continuous).inter (cone_open s)
  have hp' : Inside D p.2.val := ⟨hp.1,fun x hx => ⟨hp.2 hx,hsub hx⟩⟩
  let O := reflected D
  have hO : IsOpen O := reflected_open hD
  let a := 2 * Real.log s
  have he : Real.exp a = s ^ 2 := by
    rw [show a = Real.log s + Real.log s from two_mul _, Real.exp_add, Real.exp_log hs, sq]
  -- the lift is local in the part of W inside the double cone
  have hDW : wedgeCoordinates '' D ⊆ W := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx.1
  have hBD : B ∈ G.net.alg (wedgeCoordinates '' cone s) := by
    have hsep' := UniqueCFT.Entropy.PulseWord.Algebra.Cyclic.mono hsep (anti (G.net.mono hDW))
    obtain ⟨B',hB',-,h₃,-⟩ := h.strong (image_open hD) hsep' (X := S.pulse p t)
      (S.pulse_mem (by rwa [image_preimage]) t)
    have h₄ : B = B' := eq_of_vacuum hsep hB (G.net.mono hDW hB') (by rw [← hΩ, hB₁, h₃])
    rw [h₄]
    exact G.net.mono (image_mono inter_subset_right) hB'
  let M := G.net.alg (wedgeCoordinates '' cone s⁻¹)
  let R := (G.net.alg (wedgeCoordinates '' O)).commutant
  have hM : C.push B ∈ M.commutant := by
    rw [← hc.disk s hs]
    exact C.push_mem_image hBD
  have hMR : M ≤ R := by
    refine G.locality _ _ (image_open hO) (image_open (cone_open _)) ?_
    rintro _ ⟨x,hx,rfl⟩ q hq
    have hx' : x ∈ outer s⁻¹ := by
      have h₃ := point_leaves hs hx.2.2 (point_negative hx.1)
      rwa [twice false (ne_of_lt hx.1)] at h₃
    have h₄ := cone_apart _ hq ⟨x,hx',rfl⟩
    unfold spacelike at h₄ ⊢
    linarith only [h₄]
  have hQR : G.net.alg Q ≤ R := by
    refine G.locality _ _ (image_open hO) hQo ?_
    rintro _ ⟨x,hx,rfl⟩ q hq
    have h₃ := h₂ (point false x) hx.2.1 q hq
    rwa [twice false (ne_of_lt hx.1)] at h₃
  let J' : E →ₗᵢ[ℂ] H := (l (-a)).toLinearIsometry.comp J
  have hJ' (x : E) : J' x = l (-a) (J x) := rfl
  let O' : Set (Point 2) := (fun x => s ^ 2 • x) '' O
  have hO' : IsOpen O' :=
    (Homeomorph.smulOfNeZero (s ^ 2) (pow_ne_zero 2 hs.ne')).isOpenMap O hO
  have hgO : Inside (wedgeCoordinates ⁻¹' (wedgeCoordinates '' O')) g := by
    rw [image_preimage]
    refine ⟨hg,hgs.trans ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,mem_reflected (hp'.2 hx) (hneg x hx),rfl⟩
  have hR (Z : H →L[ℂ] H) (hZ : Z ∈ R) :
      compress J' Z ∈ ((net S).alg (wedgeCoordinates '' O')).commutant := by
    have h₃ : (l a).conjStarAlgEquiv Z ∈ (G.net.alg (wedgeCoordinates '' O')).commutant := by
      have h₄ : _ ∈ conjugate (l a) (G.net.alg (wedgeCoordinates '' O)).commutant :=
        conjugate_mem (u := l a) hZ
      rw [← conjugate_commutant, hc.dilate a _ (image_open hO), he, image_image] at h₄
      convert h₄ using 3
      rw [image_image]
      exact image_congr fun x _ => map_smul wedgeCoordinates _ x
    have h₅ := h.commutant _ (image_open hO') _ h₃
    have h₆ : compress J' Z = compress J ((l a).conjStarAlgEquiv Z) := by
      refine ContinuousLinearMap.ext fun x => ext_inner_right ℂ fun y => ?_
      rw [compress_inner, compress_inner, hJ', hJ', LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
        flow_symm, ← (l a).inner_map_map]
      congr 1
      rw [l.neg]
      exact (l a).apply_symm_apply _
    rwa [h₆]
  refine VonNeumannAlgebra.mem_commutant_iff.mpr fun Z hZ => ?_
  refine (turned_commute S (J' := J') (g := g) (K := (net S).alg (wedgeCoordinates '' O')) (R := R)
    ?_ ?_ ?_ hB₁ hB₂ (fun n => ?_) hM hMR ?_ hR (hQR hZ)).symm
  · rw [hΩ]
    exact G.cyclic _ (image_open (cone_open _)) ⟨_,0,by
      change |(0 : Point 2) 0| + ‖Projection.Inversion.plane 0‖ < s⁻¹
      rw [show Projection.Inversion.plane 0 = 0 from rfl]
      simpa using hs,rfl⟩
  · rw [hΩ]
    exact hc.act
  · rw [hJ', hΩ]
    exact hc.fixed _
  · rw [hJ', ← hgn n]
    change _ = l (-a) (l a _)
    rw [l.neg]
    exact ((l a).symm_apply_apply _).symm
  · exact (pulses S _ (image_open hO')).weak p.1 hgO

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner
