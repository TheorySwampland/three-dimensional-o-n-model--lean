module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Limit

/-! # The magnetic limit at a fixed pair displacement -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open ConstructiveQFT.Model.Ising3D.ScalingLimit (translationSite)
open scoped Topology

/-- Rewriting a center and its spectators as a single configuration
preserves the null exceptional set for the two displaced points. -/
theorem ae_splitSites {v : Point 2} (hv : v ≠ 0) (n : ℕ) :
    ∀ᵐ Y : Config 2 (n+1), Function.Injective (Insertion.pairConfig v (Y 0, Fin.tail Y)) := by
  have hm := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => Point 2) 0
  have he : ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Point 2) 0) =
      (fun Y : Config 2 (n+1) => (Y 0, Fin.tail Y)) := by
    funext Y
    simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  rw [he] at hm
  exact hm.quasiMeasurePreserving.ae (Insertion.ae_pairConfig hv n)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {n : ℕ}

/-- The moving magnetic word applies to the exact cell representatives of
the physical pair and all the other legs, with no rate assumption. -/
theorem magneticPair_tendsto_of_injective (h : HasSpinKernelLimit ν z K (n+2))
    (t : Spacing) (l : Fin n → Fin 2) (j : Fin 3) (s : Bool) (i : Fin 2)
    {Y : Config 2 (n+1)}
    (hy : Function.Injective (Insertion.pairConfig ((Real.sqrt 2 * t.val) • faceDirection j s)
      (Y 0, Fin.tail Y))) :
    let v := (Real.sqrt 2 * t.val) • faceDirection j s
    Tendsto (fun R => magneticPair ν z t R l j s i (translationSite (ratioMesh t R).val ∘ Y))
      atTop (𝓝 (K (n+2) (Fin.cons i (Fin.cons i l)) (Insertion.pairConfig v (Y 0, Fin.tail Y)))) := by
  let v := (Real.sqrt 2 * t.val) • faceDirection j s
  let X := Insertion.pairConfig v (Y 0, Fin.tail Y)
  refine tendsto_iff_seq_tendsto.mpr fun R hR => ?_
  have ha : Vanishing (ratioMesh t ∘ R) := (ratioMesh_vanishing t).comp hR
  have hx := Stencil.tendsto_config ha (tendsto_const_nhds (x := X))
  refine (h (Fin.cons i (Fin.cons i l)) X hy _ ha _ hx).congr fun k => ?_
  dsimp only [Function.comp_apply, magneticPair]
  rw [splitSites_translate]
  rfl

/-- Lebesgue-almost-everywhere limit in the variables integrated by the
single-split contact formula, including the stress center itself. -/
theorem magneticPair_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (t : Spacing) (l : Fin n → Fin 2) (j : Fin 3) (s : Bool) (i : Fin 2) :
    let v := (Real.sqrt 2 * t.val) • faceDirection j s
    ∀ᵐ Y : Config 2 (n+1), Tendsto
      (fun R => magneticPair ν z t R l j s i (translationSite (ratioMesh t R).val ∘ Y))
      atTop (𝓝 (K (n+2) (Fin.cons i (Fin.cons i l)) (Insertion.pairConfig v (Y 0, Fin.tail Y)))) := by
  have hv : (Real.sqrt 2 * t.val) • faceDirection j s ≠ 0 :=
    smul_ne_zero (mul_ne_zero (by positivity) t.property.ne') (faceDirection_ne_zero j s)
  exact (ae_splitSites hv n).mono fun _ hy =>
    magneticPair_tendsto_of_injective (spinKernelLimit_of_conformal hν hS h _) t l j s i hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
