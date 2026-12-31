module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Word.Trace
import UniqueCFT.Conformal.Modular.Tomita
import Mathlib.Tactic.Linarith

/-! The quarter turn on physical magnetic words works for an
arbitrary bounded test in the physical algebra. Only the insertion
on the upper rim is required to be a magnetic multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Quarter

open Complex Set Filter
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : ℝ → H →ₗᵢ[ℂ] H} {v w x x' y y' u : H} {A : H →L[ℂ] H} {θ : ℝ}

open scoped Real
variable {ι : Type*} {l k : List (ℝ × ι)} {s : ℝ}
    {W : List (ℝ × ι) → H} {V : ℝ → H}

open Critical MeasureTheory
open UniqueCFT.Modular
open UniqueCFT.Geometry.Wedge (conjugate mem_conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply)
open ContinuousLinearMap
open Recovery.Plane (space vacuum)

variable {M : VonNeumannAlgebra H} {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}
    {X : ι → Field 2 → ℝ} {c : ι → ℝ}

def test (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (A : H →L[ℂ] H) (s : ℝ) :=
  along (standard h h') (star A Ω) s

theorem test_norm (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (ha : A ∈ M) :
    ‖test h h' A (π/2)‖^2 ≤ ‖star A Ω‖*‖A Ω‖ := by
  have hg := local_graph h h' (star_mem ha)
  rw [star_star] at hg
  exact along_mid hg

private theorem test_first (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (ha : A ∈ M)
    (t : ℝ) (z : H) :
    ⟪unitary (standard h h') t Ω,A (unitary (standard h h') t z)⟫_ℂ =
    ⟪unitary (standard h h') (-t) (test h h' A 0),z⟫_ℂ := by
  rw [unitary_vacuum h h',test,along_zero (local_graph h h' (star_mem ha)),
    ← adjoint_inner_left,star_eq_adjoint]
  let U := unitary (standard h h') t
  change ⟪adjoint A Ω,U z⟫_ℂ = ⟪U.symm (adjoint A Ω),z⟫_ℂ
  rw [← U.inner_map_map (U.symm (adjoint A Ω)) z,LinearIsometryEquiv.apply_symm_apply]

private theorem pass (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (ha : A ∈ M) {B : H →L[ℂ] H} (hb : B ∈ M.commutant) (hs : IsSelfAdjoint B)
    (t : ℝ) (x y : H) :
    let U := unitary (standard h h') t
    ⟪U (B x),A (U y)⟫_ℂ = ⟪U x,A (U (B y))⟫_ℂ := by
  let U := unitary (standard h h') t
  let C := U.conjStarAlgEquiv.symm A
  have he : C ∈ M := mem_conjugate.mp (show A ∈ conjugate U M by rw [automorphism h h' t]; exact ha)
  have hi (x y : H) : ⟪U x,A (U y)⟫_ℂ = ⟪x,C y⟫_ℂ := by
    change _ = ⟪x,U.symm (A (U y))⟫_ℂ
    rw [← U.inner_map_map x _,LinearIsometryEquiv.apply_symm_apply]
  dsimp only
  rw [hi,hi,← adjoint_inner_right,← star_eq_adjoint,hs.star_eq,
    ← mul_apply_eq_comp,← VonNeumannAlgebra.mem_commutant_iff.mp hb _ he,mul_apply_eq_comp]

theorem trace (g : ∀ i, TraceAction M j (c i) (X i))
    (hΩ : j (vacuum Q) = Ω) (he : AngleReach j (standard h h') ht) (ha : A ∈ M) :
    Trace (fun t => (unitary (standard h h') t).toLinearIsometry)
      A (traceWord g) (test h h' A) := by
  refine ⟨fun t z => ?_,fun t i l k => ?_,(traceWords g hΩ he).reach,?_⟩
  · rw [traceWord_nil,hΩ]
    exact test_first h h' ha t z
  · obtain ⟨B,hB,hs,_,hb⟩ := traceWord_append g i
    rw [hb,hb]
    exact pass h h' ha hB hs t _ _
  intro θ s hu hs
  have hh : θ-s+s ≤ π := by linarith only [hu.2,Real.pi_pos]
  have hq := along_reach (local_graph h h' (star_mem ha)) (sub_nonneg.mpr hs.2) hs.1 hh
  rw [sub_add_cancel] at hq
  exact hq

theorem turn_word (g : ∀ i, TraceAction M j (c i) (X i))
    (hΩ : j (vacuum Q) = Ω) (he : AngleReach j (standard h h') ht) (ha : A ∈ M)
    (hl : Before (π/2) l) (hk : After (π/2) k) :
    ⟪traceWord g l,A (traceWord g k)⟫_ℂ =
    ⟪test h h' A (π/2),traceWord g (fold (π/2) l k)⟫_ℂ :=
  (trace g hΩ he ha).read (traceWords g hΩ he).zero hl hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Quarter
