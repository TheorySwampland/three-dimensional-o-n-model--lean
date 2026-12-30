module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic.Exterior

/-! The unitary determined by two holes agrees with that of every smaller pair. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic

open Critical MeasureTheory
open Thermal.Dose.Transport.Physical
open Planar.Recovery.Plane.Arm.Collar (Codes)
open Planar.Recovery.Plane.Arm.Product (cut)

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {μ : FieldLaw 2} {a : Face μ H} {b : Face μ K} {X Y : Set ℂ} {U V : H ≃ₗᵢ[ℂ] K}

/-- The two local algebras commute in common coordinates. -/
@[expose] def Opposed (a : Face μ H) (b : Face μ K) (U : H ≃ₗᵢ[ℂ] K) (X Y : Set ℂ) : Prop :=
  ∀ A ∈ a.net X, ∀ A' ∈ b.net Y, Commute (U.conjStarAlgEquiv A) A'

theorem Opposed.symm (h : Opposed a b U X Y) : Opposed b a U.symm Y X := by
  intro A' hA' A hA
  have hc := (h A hA A' hA').symm
  have he : U.symm.conjStarAlgEquiv (U.conjStarAlgEquiv A) = A := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_symm,
      LinearIsometryEquiv.symm_apply_apply]
  simpa only [he] using hc.map U.symm.conjStarAlgEquiv

structure Agreement (a : Face μ H) (b : Face μ K) (U : H ≃ₗᵢ[ℂ] K) (X Y : Set ℂ) : Prop where
  cone : ∀ x, U x ∈ b.cone ↔ x ∈ a.cone
  vacuum : U a.Ω = b.Ω
  first : Carries a b U X
  second : Carries a b U Y
  separate : Opposed a b U X Y
  unique : ∀ V : H ≃ₗᵢ[ℂ] K, (∀ x, V x ∈ b.cone ↔ x ∈ a.cone) →
    Carries a b V X → Carries a b V Y → V = U

theorem Agreement.nested {X' Y' : Set ℂ} (h : Agreement a b U X Y) (k : Agreement a b V X' Y')
    (hx : X ⊆ X') (hy : Y ⊆ Y') : U = V :=
  k.unique U h.cone (h.first.mono hx) (h.second.mono hy)

variable {B : Board a.net a.D a.cone X Y} {B' : Board b.net b.D b.cone X Y} {C : Codes μ X Y}

private theorem join_unique (hB : B.Recorded a.Ω a.j C) (hB' : B'.Recorded b.Ω b.j C)
    (h : B.T.law = B'.T.law) (hp : ∀ x, V x ∈ b.cone ↔ x ∈ a.cone)
    (hX : Carries a b V X) (hY : Carries a b V Y) : V = join B B' h := by
  let W := V.trans (join B B' h).symm
  have hc (s hs) (e : ∀ x, V (B.E.conjStarAlgEquiv (cut B.T.law s hs) x) =
      B'.E.conjStarAlgEquiv (cut B'.T.law s hs) (V x)) :
      Commute W.toLinearIsometry.toContinuousLinearMap (B.E.conjStarAlgEquiv (cut B.T.law s hs)) := by
    refine ContinuousLinearMap.ext fun x => (join B B' h).injective ?_
    change join B B' h (W (B.E.conjStarAlgEquiv (cut B.T.law s hs) x)) =
      join B B' h (B.E.conjStarAlgEquiv (cut B.T.law s hs) (W x))
    rw [join_cut]
    simp only [W, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply, e]
  have hw : ∀ x, W x = x := by
    refine identity_of_sides B a.masa W ?_ (fun s hs => hc _ _ ?_) (fun s hs => hc _ _ ?_)
    · intro x hx
      rw [← join_cone B B' h, show join B B' h (W x) = V x from LinearIsometryEquiv.apply_symm_apply _ _]
      exact (hp x).mpr hx
    · exact hY _ (C.measurable_slot 0 hs) _ (B.first s hs) _ (B'.first s hs)
        (hB.marks _ (sideA_measurable hs)) (hB'.marks _ (sideA_measurable hs))
    · exact hX _ (C.measurable_slot 1 hs) _ (B.second s hs) _ (B'.second s hs)
        (hB.marks _ (sideB_measurable hs)) (hB'.marks _ (sideB_measurable hs))
  exact LinearIsometryEquiv.ext fun x => (join B B' h).symm_apply_eq.mp (hw x)

/-- Agreement for a common choice of exterior records, with no equality of the reset weights. -/
theorem exists_agreement (hB : B.Recorded a.Ω a.j C) (hB' : B'.Recorded b.Ω b.j C)
    (oX : IsOpen X) (nX : X.Nonempty) (oY : IsOpen Y) (nY : Y.Nonempty) :
    ∃ U, Agreement a b U X Y := by
  have hρ := hB.base.trans hB'.base.symm
  have hμ := hB.first.trans hB'.first.symm
  have hν := hB.second.trans hB'.second.symm
  have h := joint_law hρ hμ hν
  exact ⟨join B B' h, join_cone B B' h, join_vacuum a.sector b.sector a.positive b.positive hB hB' h,
    carries_first hB hB' h oX nX, carries_second hB hB' h oY nY,
    fun _ hx _ hy => join_separate B B' hρ hμ hν hx hy, fun _ => join_unique hB hB' h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic
