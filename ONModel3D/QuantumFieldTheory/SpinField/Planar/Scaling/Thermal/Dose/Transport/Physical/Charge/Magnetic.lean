module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Atom.Support
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Charge.Cover
import Mathlib.Tactic.Linarith

/-! The closed span of the multipliers on the vacuum is an invariant part, and it is the
common kernel of all other parts. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open Planar.Recovery.Plane.Arm.Collar (positive)
open Planar.Recovery.Plane.Arm.Product (cut)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open MeasureTheory
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {K : H →L[ℂ] H} {X Y : Set ℂ}

/-- The projection onto the closed multiplier orbit of an invariant nonnegative vector is an
invariant multiplier. -/
theorem orbit_projection (B : Board M D P X Y) (hD : D.commutant = D) (hk : ∀ x ∈ P, K x ∈ P) (hs : K.adjoint = K)
    {Ω : H} (hΩ : Ω ∈ P) (hK : K Ω = Ω) {N : Submodule ℂ H} [N.HasOrthogonalProjection]
    (hN : closure (Set.range fun A : D => A.val Ω) = N) :
    N.starProjection ∈ D ∧ Commute N.starProjection K := by
  let p := N.starProjection
  have hab {A A' : H →L[ℂ] H} (hA : A ∈ D) (hA' : A' ∈ D) : Commute A A' :=
    VonNeumannAlgebra.mem_commutant_iff.mp (hD.ge hA') A hA
  have hmem (A : D) : A.val Ω ∈ N := by
    rw [← SetLike.mem_coe, ← hN]
    exact subset_closure ⟨A, rfl⟩
  have hinv {A : H →L[ℂ] H} (hA : A ∈ D) : ∀ x ∈ N, A x ∈ N := fun x hx => by
    rw [← SetLike.mem_coe, ← hN] at hx ⊢
    refine map_mem_closure A.continuous hx ?_
    rintro _ ⟨A', rfl⟩
    exact ⟨⟨A * A'.val, mul_mem hA A'.property⟩, rfl⟩
  have hp : p ∈ D := by
    rw [← hD]
    exact VonNeumannAlgebra.mem_commutant_iff.mpr fun A hA =>
      (projection_commute (hinv hA) (hinv (star_mem hA))).symm
  refine ⟨hp, ?_⟩
  have hpp : p * p = p := N.isIdempotentElem_starProjection
  have hpa : p.adjoint = p := isSelfAdjoint_starProjection N
  have hpΩ : p Ω = Ω := Submodule.starProjection_eq_self_iff.mpr (hmem 1)
  obtain ⟨f, rfl⟩ := B.E.surjective Ω
  have hf := (B.cone f).mp hΩ
  have hKf : B.flat K f = ((1 : ℝ) : ℂ) • f := B.E.injective (by rw [B.flat_apply, hK, Complex.ofReal_one, one_smul])
  have hc := support_commute (B.flat_keeps.mpr hk) (by rw [B.flat_adjoint, hs]) hf hKf
  let q := B.E.conjStarAlgEquiv (cut B.T.law (support f) (support_measurable f))
  have hq : q ∈ D := B.cuts _ _
  have hqf : B.flat q = cut B.T.law (support f) (support_measurable f) := B.flat_back _
  have hqK : Commute q K := B.flat_commute.mp (by rw [hqf]; exact hc)
  have hqΩ : q (B.E f) = B.E f := by rw [← B.flat_apply, hqf, cut_support hf]
  -- The two projections agree.
  have h₁ : q * p = p := by
    refine ContinuousLinearMap.ext fun x => ?_
    have hx : p x ∈ N := N.starProjection_apply_mem x
    have hcl : IsClosed {y : H | q y = y} := isClosed_eq q.continuous continuous_id
    have hsub : (N : Set H) ⊆ {y : H | q y = y} := by
      rw [← hN]
      refine closure_minimal ?_ hcl
      rintro _ ⟨A, rfl⟩
      change q (A.val (B.E f)) = A.val (B.E f)
      rw [show q (A.val (B.E f)) = A.val (q (B.E f)) from DFunLike.congr_fun (hab hq A.property).eq _, hqΩ]
    exact hsub hx
  have h₂ : q * p = q := by
    obtain ⟨t, ht, he⟩ := B.projection hD.ge hp hpp hpa
    refine B.E.conjStarAlgEquiv.symm.injective ?_
    change B.flat (q * p) = B.flat q
    rw [B.flat_mul, hqf, he]
    have htf : cut B.T.law t ht f = f := B.E.injective (by rw [← he, B.flat_apply, hpΩ])
    have h₃ : cut B.T.law (support f) (support_measurable f) * cut B.T.law tᶜ ht.compl = 0 :=
      zero_of_positive fun y hy => by
        refine cut_of_orthogonal hf (cut_positive _ _ _ hy) ?_
        have h₄ := (cut B.T.law t ht).adjoint_inner_left (cut B.T.law tᶜ ht.compl y) f
        have h₅ : cut B.T.law t ht (cut B.T.law tᶜ ht.compl y) = 0 :=
          DFunLike.congr_fun (cut_split (μ := B.T.law) t ht).2.2.1 y
        rw [Planar.Recovery.Plane.Arm.Product.cut_adjoint, htf, h₅, inner_zero_right] at h₄
        exact congrArg Complex.re h₄
    have h₆ := (cut_split (μ := B.T.law) t ht).2.2.2
    calc
      _ = cut B.T.law (support f) (support_measurable f) * (cut B.T.law t ht + cut B.T.law tᶜ ht.compl) := by
        rw [mul_add, h₃, add_zero]
      _ = _ := by rw [h₆, mul_one]
  have h₇ : p = q := h₁.symm.trans h₂
  change Commute p K
  rw [h₇]
  exact hqK

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
