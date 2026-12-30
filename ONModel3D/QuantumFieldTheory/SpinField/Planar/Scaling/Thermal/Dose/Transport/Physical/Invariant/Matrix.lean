module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant.Model
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Charge.Cover
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge.Average

/-! The irreducibility of the full net gives nonzero local matrix elements.
For equal charges the local operator can be taken invariant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Motion)
open Selection.Threshold (Fiber level)
open Equator.Loop.Time.Light.Symmetry
open UniqueCFT.Geometry.Wedge (conjugate)
open UniqueCFT.Modular.Inclusion (StandardAt)
open Equator.Rigid.Special.Axis.MagneticNet.Charge
open scoped ComplexConjugate
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : UniqueCFT.Geometry.Wedge.Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {K m : H →L[ℂ] H}

    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {j : E →ₗᵢ[ℂ] H}

namespace Model

variable (a : Model M D Ω J K m j)

open UniqueCFT.Entropy.Planar (dual)

private def testOrbit (M : Set ℂ → VonNeumannAlgebra H) (y : H) : Set H :=
  {z | ∃ A : Set ℂ, Bornology.IsBounded A ∧ ∃ X ∈ M A, X y = z}

private theorem total (hb : Ambient Ω M) {y : H} (hy : y ≠ 0) (x : H) :
    x ∈ (Submodule.span ℂ (testOrbit M y)).topologicalClosure := by
  let L := (Submodule.span ℂ (testOrbit M y)).topologicalClosure
  have hl : IsClosed (L : Set H) := isClosed_closure
  let : CompleteSpace L := hl.completeSpace_coe
  have hi {A : Set ℂ} (ha : Bornology.IsBounded A) {X : H →L[ℂ] H} (hx : X ∈ M A) :
      ∀ z ∈ L, X z ∈ L := by
    have hs : Submodule.span ℂ (testOrbit M y) ≤ L.comap X.toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨B,hB,Y,hY,rfl⟩
      refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
      exact ⟨A ∪ B,ha.union hB,X*Y,
        mul_mem (hb.generated.mono Set.subset_union_left hx) (hb.generated.mono Set.subset_union_right hY),rfl⟩
    exact fun _ hz => closure_minimal (t := X ⁻¹' (L : Set H))
      (s := (Submodule.span ℂ (testOrbit M y) : Set H)) hs (hl.preimage X.continuous) hz
  let q := L.starProjection
  have hq : IsSelfAdjoint q := isSelfAdjoint_starProjection L
  have hU : M Set.univ ≤ dual {q} := by
    refine hb.generated.generate _ _ isOpen_univ fun z _ => ⟨Metric.ball z 1,Metric.isOpen_ball,
      Metric.mem_ball_self one_pos,fun X hx => (dual_iff hq).mpr ?_⟩
    exact projection_commute (N := L) (hi Metric.isBounded_ball hx) (hi Metric.isBounded_ball (star_mem hx))
  have hc : q ∈ (M Set.univ).commutant := VonNeumannAlgebra.mem_commutant_iff.mpr fun _ hx =>
    ((dual_iff hq).mp (hU hx)).symm
  obtain ⟨c,hc'⟩ := hb.scalar q hc
  have hf : q y = y := Submodule.starProjection_eq_self_iff.mpr
    (Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨disc 1,Metric.isBounded_ball,1,one_mem _,rfl⟩))
  have he : c = 1 := by
    apply smul_left_injective ℂ hy
    rw [hc'] at hf
    exact (show c • y = y from hf).trans (one_smul ℂ y).symm
  apply Submodule.starProjection_eq_self_iff.mp
  change q x = x
  rw [hc',he,one_smul]
  rfl

theorem element_nonzero (hb : Ambient Ω M) {x y : H} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ A : Set ℂ, IsOpen A ∧ Bornology.IsBounded A ∧ A.Nonempty ∧ ∃ X ∈ M A, ⟪x,X y⟫_ℂ ≠ 0 := by
  by_contra! ht
  have hi : (Submodule.span ℂ (testOrbit M y)).topologicalClosure ≤ (innerSL ℂ x).ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) (innerSL ℂ x).isClosed_ker
    rintro _ ⟨B,hB,X,hX,rfl⟩
    obtain ⟨r,hr,hr'⟩ := hB.subset_ball_lt 0 0
    exact ht (disc r) Metric.isOpen_ball Metric.isBounded_ball (Metric.nonempty_ball.mpr hr) X
      (hb.generated.mono hr' hX)
  exact hx (inner_self_eq_zero.mp (show ⟪x,x⟫_ℂ = 0 from hi (total hb hy x)))

include a in
theorem invariant_element {χ : Character (stabilizer M j)}
    {x y : H} (hx : Has χ x) (hy : Has χ y) (hx' : x ≠ 0) (hy' : y ≠ 0) :
    ∃ A : Set ℂ, Bornology.IsBounded A ∧ ∃ X ∈ M A,
      (∀ u : stabilizer M j, u.val.conjStarAlgEquiv X = X) ∧ ⟪x,X y⟫_ℂ ≠ 0 := by
  obtain ⟨A,ho,hb,hn,X,hX,hZ⟩ := element_nonzero a.ambient hx' hy'
  obtain ⟨Y,hY,hf,he⟩ := character_average _ a.abelian a.compact a.fixed (a.standard ho hn hb).2
    (fun u => ((mem_stabilizer.mp u.property).2 A ho).le)
    (fun _ => 1) (fun _ => norm_one) (fun _ _ => (one_mul _).symm) X hX
  refine ⟨A,hb,Y,hY,fun u => (hf u).trans (one_smul _ _),?_⟩
  rw [he x y]
  · exact hZ
  · intro u
    rw [element hx hy]
    change χ.val u * conj (χ.val u) * _ = _
    rw [mul_comm (χ.val u),character_cancel (χ.property.1 u)]

end Model

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant
