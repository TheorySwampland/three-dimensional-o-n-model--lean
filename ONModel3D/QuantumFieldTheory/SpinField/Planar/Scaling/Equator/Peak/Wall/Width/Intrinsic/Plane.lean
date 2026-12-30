module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic.Atlas
public import UniqueCFT.Entropy.Planar.Equivalence
public import UniqueCFT.Entropy.Notch.Seam
import Mathlib.Tactic.Linarith

/-! Commutation of small balls in different realizations determines all open
algebras by generation and bounded-region duality. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic

open Critical Metric Set
open UniqueCFT.Entropy.Planar (represent represent_le mem_represent)
open UniqueCFT.Entropy.Notch (Outer)
open UniqueCFT.Entropy.PulseWord.Algebra (anti)

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {μ : FieldLaw 2} {a : Face μ H} {b : Face μ K} {X Y : Set ℂ} {U : H ≃ₗᵢ[ℂ] K}

theorem Opposed.le (h : Opposed a b U X Y) : b.net Y ≤ (represent U (a.net X)).commutant := by
  intro A' hA'
  refine VonNeumannAlgebra.mem_commutant_iff.mpr fun A hA => ?_
  obtain ⟨L, rfl⟩ : ∃ L, U.conjStarAlgEquiv L = A := ⟨_, U.conjStarAlgEquiv.apply_symm_apply _⟩
  rw [mem_represent, StarAlgEquiv.symm_apply_apply] at hA
  exact h L hA A' hA'

private theorem Locality.inside (h : Locality a b U) (hb : Outer b.net) (ho : IsOpen X) :
    represent U (a.net X) ≤ b.net X := by
  apply (represent_le U).mpr
  refine a.sector.ambient.generated.generate X _ ho fun x hx => ?_
  obtain ⟨r, hr, hrX⟩ := isOpen_iff.mp ho x hx
  let d := r/16
  have hd : 0 < d := div_pos hr (by norm_num)
  refine ⟨ball x d, isOpen_ball, mem_ball_self hd, (represent_le U).mp ?_⟩
  let L := represent U (a.net (ball x d))
  have he : b.net (closedBall x (8*d))ᶜ ≤ L.commutant := by
    refine b.sector.ambient.generated.generate _ _ isClosed_closedBall.isOpen_compl fun y hy => ?_
    have hxy : 8*d ≤ dist x y := by
      rw [dist_comm]
      exact (not_le.mp fun hl => hy (mem_closedBall.mpr hl)).le
    exact ⟨ball y d, isOpen_ball, mem_ball_self hd, (h x y d hd hxy).le⟩
  have hsub : closure (closedBall x (8*d)) ⊆ X := by
    rw [isClosed_closedBall.closure_eq]
    exact (closedBall_subset_ball (by unfold d; linarith)).trans hrX
  have hx' := hb isBounded_closedBall ho ⟨x, hx⟩ hsub
  rw [isClosed_closedBall.closure_eq] at hx'
  exact L.commutant_commutant.ge.trans ((anti he).trans hx')

/-- The same unitary identifies the two plane nets on every open region. -/
theorem Locality.plane (h : Locality a b U) (ha : Outer a.net) (hb : Outer b.net) (ho : IsOpen X) :
    represent U (a.net X) = b.net X :=
  le_antisymm (h.inside hb ho) ((represent_le U.symm).mp (h.symm.inside ha ho))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic
