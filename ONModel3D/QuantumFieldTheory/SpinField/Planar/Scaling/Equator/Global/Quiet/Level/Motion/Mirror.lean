module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Diamond
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Window
public import UniqueCFT.Conformal.Modular.Inclusion.Path
import UniqueCFT.Conformal.Modular.Tomita
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.HalfTurn

/-! The modular conjugation of an algebra that contains a copy of the magnetic
fields of the unit diamond. On fields at spacelike distance from the centre
it is the inversion of the diamond, and it moves every word of such fields
letter by letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom Complex
open Projection (Inside Pulses leg Sector Reduces Reverses)
open Projection.Inversion (region TwoPoint window window_inside)
open Rigid.Special.Axis.MagneticNet (compress)
open UniqueCFT.Diamond (minkowski)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open scoped InnerProductSpace ComplexConjugate Real

variable {E H K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : JointField 2 E (Fin 2)} {J : E →ₗᵢ[ℂ] H} {M : VonNeumannAlgebra H} {Δ c : ℝ}

/-- An antiunitary that exchanges the larger algebra with its commutant and
moves the single fields moves the words. -/
theorem Sees.turn [CompleteSpace E] {N N' : VonNeumannAlgebra E} {D D' : Set (Point 2)}
    (h : Sees J M N) (h' : Sees J M.commutant N') (hp : Pulses A N D) (hp' : Pulses A N' D')
    (hc : Cyclic M (J A.vacuum.val)) {C : Conjugation H}
    (hv : C.act (J A.vacuum.val) = J A.vacuum.val) (hC : C.image M = M.commutant) {v w : Reading}
    (hw : List.Forall₂ (fun a b => a.1 = b.1 ∧ Inside D a.2 ∧ Inside D' b.2 ∧
      C.act (J (leg A a.1 a.2)) = J (leg A b.1 b.2)) v w) :
    C.act (J (value A v)) = J (value A w) := by
  induction hw with
  | nil => exact hv
  | @cons a b v w hab _ ih =>
    obtain ⟨-,ha,hb,hl⟩ := hab
    apply ext_inner_left ℂ
    suffices he : (fun y => ⟪y,C.act (J (value A (a :: v)))⟫_ℂ) =
        fun y => ⟪y,J (value A (b :: w))⟫_ℂ from congrFun he
    apply DenseRange.equalizer hc (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)
    funext B
    let B' := C.push B.val
    have hB : B' ∈ M.commutant := by
      rw [← hC]
      exact C.push_mem_image B.property
    have hB₂ : B.val ∈ M.commutant.commutant := by
      rw [VonNeumannAlgebra.commutant_commutant]
      exact B.property
    have hx (x : H) : C.act (B' x) = B.val (C.act x) := C.twice _
    change ⟪B.val (J A.vacuum.val),C.act (J (value A (a :: v)))⟫_ℂ =
      ⟪B.val (J A.vacuum.val),J (value A (b :: w))⟫_ℂ
    have he : ⟪J (value A v),B' (J (leg A a.1 a.2))⟫_ℂ =
        ⟪J (value A (a :: v)),B' (J A.vacuum.val)⟫_ℂ := by
      rw [← inner_conj_symm,← h.pass hp hB ha,inner_conj_symm]
    rw [h'.pass hp' hB₂ hb,← hl,← ih,← hx,C.inner_eq,he,
      ← C.inner_eq (B' (J A.vacuum.val)),hx,hv]

variable (h : Placed A J M Δ) (S : Sector A region K)

include h S

/-- The conjugation inverts the single fields at spacelike distance from the centre. -/
theorem Placed.mirror_leg {a : Fin 2} {R : E →ₗᵢ[ℂ] E} (hR : ∀ f, R (leg A 0 f) = leg A a f)
    (ht : TwoPoint A Δ c) (hΔ : 0 ≤ Δ) {θ : Conjugation E} (hr : Reverses A θ)
    {f : RealTest} (hf : Inside region f) (hs : ∀ x ∈ tsupport ⇑f, minkowski x x < 0) :
    (mirror h.base).act (J (leg A a f)) =
      J (leg A a (window false Δ hf fun x hx => (hs x hx).ne)) := by
  have hb := (S.of_twoPoint ht hΔ).2.branch ht hf (fun x hx => (hs x hx).ne)
    (fun x hx y hy => mul_pos_of_neg_of_neg (hs x hx) (hs y hy)) (norm_one (α := ℂ))
    (fun _ hx _ hy => Projection.Inversion.space_phase Δ hx (hf.2 hy) (hs _ hy))
  rw [one_smul] at hb
  have hp := hb.reflection hf
  have hd := h.reduces S hR (S.inverts_of_twoPoint ht hΔ hr) hr
  let U := ((J.comp R).comp S.embed).toContinuousLinearMap
  have hm := polar_of_graph_pair S.space (standard h.base.1 h.base.2) U U hd.graph hd.adjoint.graph
    (S.vector f)
  change polar (standard h.base.1 h.base.2) (J (R (S.embed (S.vector f)))) =
    J (R (S.embed (polar S.space (S.vector f)))) at hm
  rw [hp,S.apply f hf,hR,hR] at hm
  exact hm

/-- Two lists of fields related by the inversion of the unit diamond. -/
def Inverted (Δ : ℝ) (v w : Reading) : Prop :=
  List.Forall₂ (fun a b : Fin 2 × RealTest => a.1 = b.1 ∧ ∃ (hf : Inside region a.2)
    (hs : ∀ x ∈ tsupport ⇑a.2, minkowski x x < 0),
    b.2 = window false Δ hf fun x hx => (hs x hx).ne) v w

/-- The conjugation inverts all words of fields at spacelike distance from the centre. -/
theorem Placed.mirrors [CompleteSpace E] {N N' : VonNeumannAlgebra E}
    (hs : Sees J M N) (hs' : Sees J M.commutant N') (hp : Pulses A N region)
    (hp' : Pulses A N' (outer 1))
    (hR : ∀ a, ∃ R : E →ₗᵢ[ℂ] E, ∀ f, R (leg A 0 f) = leg A a f)
    (ht : TwoPoint A Δ c) (hΔ : 0 ≤ Δ) {θ : Conjugation E} (hr : Reverses A θ)
    {v w : Reading} (hv : Inverted Δ v w) :
    (mirror h.base).act (J (value A v)) = J (value A w) := by
  refine hs.turn hs' hp hp' h.base.1 (modularConjugation_vacuum h.base.1 h.base.2)
    (conjugation_image h.base.1 h.base.2) (hv.imp ?_)
  rintro ⟨a,f⟩ ⟨b,g⟩ ⟨he,hf,hm,hg⟩
  dsimp only at he hf hm hg
  subst he
  subst hg
  obtain ⟨R,hR⟩ := hR a
  exact ⟨rfl,hf,window_inside false Δ hf (fun x hx => (hm x hx).ne)
      fun x hx => point_outer (hf.2 hx) (hm x hx),
    h.mirror_leg S hR ht hΔ hr hf hm⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk
