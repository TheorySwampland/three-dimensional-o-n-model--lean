module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Board.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Side
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Couple

/-! When two boards use the same exterior records, one can use the left reset of
one board with the right reset of the other. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic

open Thermal.Dose.Transport.Physical
open Planar.Recovery.Plane.Arm.Collar (positive)
open Planar.Recovery.Plane.Arm.Product (Code cut)
open Planar.Recovery.Plane.Arm.Product.Reset (Table)
open MeasureTheory

def changeLaw {μ ν : Measure (Code × Code × Code)} (h : μ = ν) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν := by
  subst ν
  exact LinearIsometryEquiv.refl _ _

private theorem changeLaw_cut {μ ν : Measure (Code × Code × Code)} (h : μ = ν) (s hs) (x) :
    changeLaw h (cut μ s hs x) = cut ν s hs (changeLaw h x) := by subst ν; rfl

private theorem changeLaw_positive {μ ν : Measure (Code × Code × Code)} (h : μ = ν) (x) :
    changeLaw h x ∈ positive ν ↔ x ∈ positive μ := by subst ν; rfl

theorem joint_law {T T' : Table Code Code Code}
    (hρ : T.ρ = T'.ρ) (hμ : T.μ = T'.μ) (hν : T.ν = T'.ν) : T.law = T'.law := by
  rw [Table.law, Table.law, hρ, hμ, hν]

private theorem joint_commute {T T' : Table Code Code Code}
    (hρ : T.ρ = T'.ρ) (hμ : T.μ = T'.μ) (hν : T.ν = T'.ν)
    {V A : Lp ℂ 2 T.law →L[ℂ] Lp ℂ 2 T.law} {R A' : Lp ℂ 2 T'.law →L[ℂ] Lp ℂ 2 T'.law}
    (hV : Resets T V T.right) (hR : Resets T' R T'.left)
    (hA : ∀ s hs, Commute A (cut T.law (sideB ⁻¹' s) (sideB_measurable hs))) (hAV : Commute A V)
    (hA' : ∀ s hs, Commute A' (cut T'.law (sideA ⁻¹' s) (sideA_measurable hs))) (hA'R : Commute A' R) :
    Commute ((changeLaw (joint_law hρ hμ hν)).conjStarAlgEquiv A) A' := by
  rcases T with ⟨ρ, μ, ν, p, a, b, _, s, _, hs, _, sp, _, sl⟩
  rcases T' with ⟨ρ', μ', ν', _, _, _, r, _, hr, _, rp, _, rl, _⟩
  change ρ = ρ' at hρ
  change μ = μ' at hμ
  change ν = ν' at hν
  subst ρ' μ' ν'
  let D : Table Code Code Code := ⟨ρ, μ, ν, p, a, b, r, s, hr, hs, rp, sp, rl, sl⟩
  exact couple (D := D) (R := R) (V := V) (M := A) (N := A') hR hV hA hAV hA' hA'R

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H}
    {N : Set ℂ → VonNeumannAlgebra K} {F : VonNeumannAlgebra K} {Q : Set K}
    {X Y : Set ℂ} (B : Board M D P X Y) (B' : Board N F Q X Y)

/-- The unitary induced by an equality of the conditional product laws. -/
def join (h : B.T.law = B'.T.law) : H ≃ₗᵢ[ℂ] K :=
  B.E.symm.trans ((changeLaw h).trans B'.E)

theorem join_cone (h : B.T.law = B'.T.law) (x : H) : join B B' h x ∈ Q ↔ x ∈ P := by
  change B'.E (changeLaw h (B.E.symm x)) ∈ Q ↔ x ∈ P
  rw [B'.cone, changeLaw_positive, ← B.cone, B.E.apply_symm_apply]

theorem join_cut (h : B.T.law = B'.T.law) (s hs) (x : H) :
    join B B' h (B.E.conjStarAlgEquiv (cut B.T.law s hs) x) =
      B'.E.conjStarAlgEquiv (cut B'.T.law s hs) (join B B' h x) := by
  simp only [join, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply, changeLaw_cut]

/-- The two operators need not belong to the same realization. -/
theorem join_separate (hρ : B.T.ρ = B'.T.ρ) (hμ : B.T.μ = B'.T.μ) (hν : B.T.ν = B'.T.ν)
    {A : H →L[ℂ] H} {A' : K →L[ℂ] K} (hA : A ∈ M X) (hA' : A' ∈ N Y) :
    Commute ((join B B' (joint_law hρ hμ hν)).conjStarAlgEquiv A) A' := by
  have hc {R} (hr : B.E.conjStarAlgEquiv R ∈ (M X).commutant) : Commute (B.flat A) R := by
    have h := B.flat_commute.mpr (show Commute A _ from VonNeumannAlgebra.mem_commutant_iff.mp hr A hA)
    rwa [B.flat_back] at h
  have hc' {R} (hr : B'.E.conjStarAlgEquiv R ∈ (N Y).commutant) : Commute (B'.flat A') R := by
    have h := B'.flat_commute.mpr (show Commute A' _ from VonNeumannAlgebra.mem_commutant_iff.mp hr A' hA')
    rwa [B'.flat_back] at h
  have he : B'.flat ((join B B' (joint_law hρ hμ hν)).conjStarAlgEquiv A) =
      (changeLaw (joint_law hρ hμ hν)).conjStarAlgEquiv (B.flat A) := by
    refine ContinuousLinearMap.ext fun x => B'.E.injective ?_
    rw [B'.flat_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
    simp only [join, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_trans,
      LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.symm_apply_apply]
    rw [← B.flat_apply, B.E.symm_apply_apply]
  rw [← B'.flat_commute, he]
  exact joint_commute hρ hμ hν B.resets_right B'.resets_left
    (fun s hs => hc (B.second s hs)) (hc B.right_far) (fun s hs => hc' (B'.first s hs)) (hc' B'.left_far)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic
end
