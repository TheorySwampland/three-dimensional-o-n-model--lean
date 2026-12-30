module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Partner
public import UniqueCFT.Conformal.Modular.Inclusion.Canonical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Phase
import UniqueCFT.Conformal.Modular.Tomita

/-! The modular group of an algebra that contains a copy of the magnetic
fields of the unit diamond. It suffices to know where single fields go: the
spacelike ones and the timelike ones with their phase lie in the symplectic
complement. Then the modular group moves every local word by the explicit
flow of the diamond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom Complex ClosedSubmodule
open Critical.Reconstruction (timeMirror)
open Projection (Inside Pulses leg Sector Reduces Reverses windows exterior phaseFactor partners)
open Projection.Inversion (region future TwoPoint)
open Projection.Shift (action action_zero action_inside)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open scoped InnerProductSpace ComplexConjugate Real

variable {E H K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : JointField 2 E (Fin 2)} {J : E →ₗᵢ[ℂ] H} {M : VonNeumannAlgebra H} {Δ c : ℝ}

/-- The modular group of the one field space is the flow of the diamond, at all times. -/
theorem sector_motion (S : Sector A region K) (ht : TwoPoint A Δ c) (hΔ : 0 ≤ Δ) {f : RealTest}
    (hf : Inside region f) (t : ℝ) :
    motion S.space t (S.vector f) = S.vector (action Δ hf t) := by
  let T := {g : RealTest // Inside region g}
  let b (g : T) : S.space.toClosedSubmodule.toSubmodule := ⟨S.vector g,S.real_window g.property⟩
  have hb : DenseRange b := by
    intro x
    rw [closure_subtype]
    have hr : Subtype.val '' Set.range b = windows S.vector region := by
      ext y
      constructor
      · rintro ⟨_,⟨g,rfl⟩,rfl⟩
        exact ⟨g.val,g.property,rfl⟩
      · rintro ⟨g,hg,rfl⟩
        exact ⟨_,⟨⟨g,hg⟩,rfl⟩,rfl⟩
    rw [hr,S.full]
    exact x.property
  let v (t : ℝ) := S.vector (action Δ hf t)
  have hd (t : ℝ) := action_inside Δ hf t
  have hv (t : ℝ) : ‖v t‖ ≤ ‖S.vector f‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖S.vector (action Δ hf t)‖ ^ 2 ≤ _
    rw [← S.embed.norm_map,← S.embed.norm_map (S.vector f),S.apply _ (hd t),S.apply _ hf,
      (ht.quadratic _ (hd t).1).2,(ht.quadratic _ hf.1).2]
    exact (Projection.Shift.invariant t ht hf).le
  have hc (g : T) : ∃ B : ℂ → ℂ, Projection.Scalar.Entry v (b g).val B := by
    refine ⟨Projection.Shift.matrix Δ c g.val hf,Projection.Shift.analytic_matrix ht g.property hf,
      Projection.Shift.continuous_matrix ht hΔ g.property hf,
      Projection.Shift.matrix_bound ht hΔ g.property hf,?_,
      Projection.Shift.matrix_upper Δ c g.property hf⟩
    intro t
    change _ = ⟪S.vector g.val,S.vector (action Δ hf t)⟫_ℂ
    rw [← S.embed.inner_map_map,S.apply _ g.property,S.apply _ (hd t),
      Projection.Shift.matrix_real Δ c g.val hf,(ht _ _ g.property.1 (hd t).1).2]
  choose B hB using hc
  obtain ⟨_,hD,-⟩ := Projection.Scalar.extend (S := S.space) hb
    (fun t => S.real_window (hd t)) hv hB
  have he := hD.motion_eq t
  rw [action_zero Δ hf] at he
  exact he.symm

/-- The positions of single fields relative to an algebra that plays the
role of the unit diamond in a larger space. -/
structure Placed (A : JointField 2 E (Fin 2)) (J : E →ₗᵢ[ℂ] H) (M : VonNeumannAlgebra H)
    (Δ : ℝ) : Prop where
  base : StandardAt M (J A.vacuum.val)
  inside : ∀ a f, Inside region f → J (leg A a f) ∈ localSpace M (J A.vacuum.val)
  outside : ∀ a f, Inside (exterior region) f →
    J (leg A a f) ∈ (localSpace M (J A.vacuum.val)).symplComp
  ahead : ∀ a f, Inside future f →
    phaseFactor Δ • J (leg A a f) ∈ (localSpace M (J A.vacuum.val)).symplComp
  behind : ∀ a f g, Inside future f → (∀ x, g x = f (timeMirror x)) →
    conj (phaseFactor Δ) • J (leg A a g) ∈ (localSpace M (J A.vacuum.val)).symplComp

namespace Placed

variable (h : Placed A J M Δ) (S : Sector A region K) {a : Fin 2} {R : E →ₗᵢ[ℂ] E}
    (hR : ∀ f, R (leg A 0 f) = leg A a f)

include h hR

/-- The one field space of every color reduces the modular group of the algebra. -/
theorem reduces {θ : Conjugation E} (hi : S.Inverts Projection.Inversion.future Δ θ)
    (hr : Reverses A θ) :
    Reduces ((J.comp R).comp S.embed).toContinuousLinearMap S.space
      (standard h.base.1 h.base.2) := by
  let L := localSpace M (J A.vacuum.val)
  let U := (J.comp R).comp S.embed
  have hu : ∀ z ∈ S.space.toClosedSubmodule, U z ∈ L := by
    intro z hz
    have hz' : z ∈ closure (windows S.vector region) := S.full.symm ▸ hz
    refine closure_minimal ?_ (L.isClosed.preimage U.continuous) hz'
    rintro _ ⟨f,hf,rfl⟩
    change J (R (S.embed (S.vector f))) ∈ L
    rw [S.apply f hf,hR]
    exact h.inside a f hf
  refine (Projection.reduces_iff_phase (V := U.toContinuousLinearMap) hu S.full
    L.isClosed.closure_eq).mpr ?_
  rintro _ ⟨f,hf,rfl⟩ y hy
  refine mem_symplComp_iff.mp (?_ : (J.comp R) (S.embed (polar S.space (S.vector f))) ∈ L.symplComp) y hy
  refine closure_minimal ?_ (L.symplComp.isClosed.preimage (J.comp R).continuous) (hi f hf)
  intro z hz
  change z ∈ Submodule.span ℝ (partners A region Projection.Inversion.future Δ θ) at hz
  change (J.comp R) z ∈ L.symplComp
  induction hz using Submodule.span_induction with
  | mem z hz =>
    rcases hz with (⟨g,hg,rfl⟩ | ⟨g,hg,rfl⟩) | ⟨g,hg,rfl⟩
    · change J (R (leg A 0 g)) ∈ _
      rw [hR]
      exact h.outside a g hg
    · change (J.comp R) (phaseFactor Δ • leg A 0 g) ∈ _
      rw [map_smul]
      change phaseFactor Δ • J (R (leg A 0 g)) ∈ _
      rw [hR]
      exact h.ahead a g hg
    · let g' : RealTest := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ timeMirror g
      have he := hr g g' hg.1 (fun _ => rfl)
      change (J.comp R) (θ.act (phaseFactor Δ • leg A 0 g)) ∈ _
      rw [map_smulₛₗ,he,map_smul]
      change conj (phaseFactor Δ) • J (R (leg A 0 g')) ∈ _
      rw [hR]
      exact h.behind a g g' hg fun _ => rfl
  | zero => rw [map_zero]; exact L.symplComp.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact L.symplComp.add_mem hx hy
  | smul r x _ hx =>
    rw [← Complex.coe_smul,map_smul,Complex.coe_smul]
    exact L.symplComp.smul_mem r hx

include S in
/-- The modular group moves the single fields by the flow of the diamond. -/
theorem moves_leg (ht : TwoPoint A Δ c) (hΔ : 0 ≤ Δ) {θ : Conjugation E} (hr : Reverses A θ)
    {f : RealTest} (hf : Inside region f) (t : ℝ) :
    boostAt (J A.vacuum.val) M (Real.exp t) (J (leg A a f)) = J (leg A a (action Δ hf t)) := by
  have hm := (h.reduces S hR (S.inverts_of_twoPoint ht hΔ hr) hr).motion t (S.vector f)
  rw [sector_motion S ht hΔ hf t] at hm
  change J (R (S.embed (S.vector (action Δ hf t)))) =
    motion (standard h.base.1 h.base.2) t (J (R (S.embed (S.vector f)))) at hm
  rw [S.apply _ (action_inside Δ hf t),S.apply _ hf,hR,hR] at hm
  rw [boostAt_eq h.base,Real.log_exp]
  exact hm.symm

end Placed

/-- The flow of the diamond on a list of real fields. -/
def Flows (Δ t : ℝ) (v w : Reading) : Prop :=
  List.Forall₂ (fun a b => a.1 = b.1 ∧ ∃ hf : Inside region a.2, b.2 = action Δ hf t) v w

/-- The modular group moves all local words by the flow of the diamond. -/
theorem Placed.moves [CompleteSpace E] (h : Placed A J M Δ) (S : Sector A region K)
    {N : VonNeumannAlgebra E} (hs : Sees J M N) (hp : Pulses A N region)
    (hR : ∀ a, ∃ R : E →ₗᵢ[ℂ] E, ∀ f, R (leg A 0 f) = leg A a f)
    (ht : TwoPoint A Δ c) (hΔ : 0 ≤ Δ) {θ : Conjugation E} (hr : Reverses A θ) {t : ℝ}
    {v w : Reading} (hv : Flows Δ t v w) :
    boostAt (J A.vacuum.val) M (Real.exp t) (J (value A v)) = J (value A w) := by
  refine hs.word hp h.base.2 ?_ ?_ (hv.imp ?_)
  · rw [boostAt_eq h.base]
    exact unitary_vacuum h.base.1 h.base.2 _
  · rw [boostAt_eq h.base]
    exact automorphism h.base.1 h.base.2 _
  rintro ⟨a,f⟩ ⟨b,g⟩ ⟨he,hf,hg⟩
  dsimp only at he hf hg
  subst he
  subst hg
  obtain ⟨R,hR⟩ := hR a
  exact ⟨rfl,hf,action_inside Δ hf t,h.moves_leg S hR ht hΔ hr hf t⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk
