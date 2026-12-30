module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant.Axes
import UniqueCFT.Analysis.Modular.Smooth
import UniqueCFT.Conformal.Modular.Generation
import Mathlib.LinearAlgebra.Complex.Module

/-! Reducing projections of both positive energy axes commute with local
operators whose two vacuum vectors belong to the closed multiplier orbit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant

open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (StandardAt)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Complex Filter
open scoped Topology InnerProductSpace Real ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open UniqueCFT.Entropy.PulseWord.Algebra (meet)
open UniqueCFT.Entropy.Planar (dual)
open UniqueCFT.Geometry.Wedge (Flow mem_conjugate)
open scoped ComplexStarModule

variable {M : ℝ → VonNeumannAlgebra E} {D : VonNeumannAlgebra E} {Ω : E}
    {l : Flow (Motion E)} {p c : ℝ → E →L[ℂ] E} {q : E →L[ℂ] E}

/-- The operator test for the unit disk. -/
theorem Axes.commute (a : Axes M Ω l p c) (hm : ∀ r s, 0 < r → r ≤ s → M r ≤ M s)
    (hd : D ≤ D.commutant) (hgen : ∀ Q : E →L[ℂ] E,
      (∀ r, 0 < r → ∀ X ∈ M r, X ∈ D → Commute Q X) → Q ∈ D.commutant)
    (hq : q ∈ D) (hp : IsSelfAdjoint q)
    (ht : ∀ r > 0, Commute q (p r)) (hc : ∀ r > 0, Commute q (c r))
    {X : E →L[ℂ] E} (hx : X ∈ M 1)
    (h₁ : X Ω ∈ closure (Set.range fun Z : D => Z.val Ω))
    (h₂ : star X Ω ∈ closure (Set.range fun Z : D => Z.val Ω)) : Commute q X := by
  let A := dual {q}
  let B := meet (M 1) A
  obtain ⟨u,k,hu,hk,hw⟩ := a.pair
  have hu' := hu.preserves hp ht
  have hk' := hk.preserves hp hc
  obtain ⟨hl,hs⟩ := hw (preservesAlgebra A) hu' hk'
  have hsmall := (hw (stable (small M A Ω)) (hu.stabilizes hu') (hk.stabilizes hk')).1
  have ha (r) (hr : 0 < r) (T) (hT : T ∈ M r) (hT' : T ∈ A) : T Ω ∈ small M A Ω :=
    expand hsmall a.scale hl a.dilate hr hT hT'
  have hD : D ≤ A := fun _ hy => (dual_iff hp).mpr
    (VonNeumannAlgebra.mem_commutant_iff.mp (hd hy) q hq)
  have hh := cover hm ha hD hgen
  let L := (orbit B Ω).topologicalClosure
  have hb : B ≤ M 1 := fun _ hy => hy.1
  have hi (t) (Y) (hy : Y ∈ B) :
      (unitary (standard a.disk.1 a.disk.2) t).conjStarAlgEquiv Y ∈ B := by
    refine ⟨?_,hs t _ hy.2⟩
    have he := (smoothCore a.disk.1 a.disk.2).automorphism t
    apply he.le
    rw [mem_conjugate,StarAlgEquiv.symm_apply_apply]
    exact hy.1
  have hsa {Y : E →L[ℂ] E} (hy : Y ∈ M 1) (hy' : IsSelfAdjoint Y) (ho : Y Ω ∈ L) :
      Commute q Y := (dual_iff hp).mp (member a.disk hb hi hy hy' ho).2
  have hr : Commute q (ℜ X : E →L[ℂ] E) := by
    refine hsa ?_ (ℜ X).property ?_
    · rw [realPart_apply_coe,← Complex.coe_smul]
      exact (M 1).toStarSubalgebra.smul_mem (add_mem hx (star_mem hx)) _
    · rw [realPart_apply_coe,← Complex.coe_smul,smul_apply,add_apply]
      exact L.smul_mem _ (L.add_mem (hh h₁) (hh h₂))
  have hj : Commute q (ℑ X : E →L[ℂ] E) := by
    refine hsa ?_ (ℑ X).property ?_
    · rw [imaginaryPart_apply_coe,← Complex.coe_smul]
      exact (M 1).toStarSubalgebra.smul_mem
        ((M 1).toStarSubalgebra.smul_mem (sub_mem hx (star_mem hx)) _) _
    · rw [imaginaryPart_apply_coe,← Complex.coe_smul,smul_apply,smul_apply,sub_apply]
      exact L.smul_mem _ (L.smul_mem _ (L.sub_mem (hh h₁) (hh h₂)))
  simpa only [realPart_add_I_smul_imaginaryPart] using hr.add_right (hj.smul_right Complex.I)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant
