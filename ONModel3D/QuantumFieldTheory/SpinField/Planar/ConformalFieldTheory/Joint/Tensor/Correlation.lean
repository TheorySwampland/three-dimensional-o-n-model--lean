module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Tensor.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reference.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Replacement.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice

/-! # Lattice correlations of the calibrated tensor

The limits along vanishing sequences of spacings are uniform over all
small positive spacings. A conformal kernel only depends on the symmetric
part of each tensor label, which is the part visible on the lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint

open Critical NonGaussian Scaling MeasureTheory Filter
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress (Tensor)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Splitting (symmetricPart)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {Δ B : ℝ} {G : ScalarStressKernel 2 (Fin 2)}
    {T : Stress.Insertion} {D : Calibration} {u : Part → ℝ}

private theorem one_label (hG : G.IsConservedTraceless) {n : ℕ} (l : Fin n → Fin 2 ⊕ Tensor)
    {x : Config 2 n} (hx : Function.Injective x) (i : Fin n) :
    G n (Function.update l i (symmetricLabel (l i))) x = G n l x := by
  cases h : l i with
  | inl k =>
    change G n (Function.update l i (.inl k)) x = _
    rw [← h, Function.update_eq_self]
  | inr A =>
    obtain ⟨hl, ht, _⟩ := hG n l x hx i
    simp only [Function.update_eq_self] at hl ht
    change G n (Function.update l i (.inr (symmetricPart A))) x = _
    have hs := hl.map_smul (1 / 2 : ℝ) (A + A.transpose)
    have ha := hl.map_add A A.transpose
    have hr : G n (Function.update l i (.inr A)) x = G n l x := by
      rw [← h, Function.update_eq_self]
    rw [symmetricPart]
    refine hs.trans ?_
    rw [ha, ht A, hr, smul_eq_mul]
    ring

/-- A conformal kernel is unchanged if all tensor labels are symmetrized. -/
theorem symmetric_word (hG : G.IsConservedTraceless) {n : ℕ} (l : Fin n → Fin 2 ⊕ Tensor)
    {x : Config 2 n} (hx : Function.Injective x) :
    G n (symmetricLabel ∘ l) x = G n l x := by
  classical
  have h (s : Finset (Fin n)) :
      G n (fun i => if i ∈ s then symmetricLabel (l i) else l i) x = G n l x := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, ite_false]
    | insert i s hi ih =>
      rw [← ih, ← one_label hG (fun i => if i ∈ s then symmetricLabel (l i) else l i) hx i]
      congr 1
      funext j
      by_cases hj : j = i
      · subst j
        simp [hi]
      · simp [hj]
  have hu := h Finset.univ
  simp only [Finset.mem_univ, ite_true] at hu
  exact hu

/-- One limit for all positive spacings and all finite differences. -/
theorem hasLatticeCorrelations (hG : G.IsConformal (fun _ => Δ))
    (hl : HasLatticeLimits ν S z Δ B G T (constantNormalization D u)) :
    HasLatticeCorrelations ν (stressObservable z (localTensor Δ B z D u)) G := by
  intro n l I A hA hi
  refine Current.Lattice.Bound.uniform_of_subsequence (a := id)
    (F := fun b => latticeCorrelation ν (stressObservable z (localTensor Δ B z D u)) b l)
    (fun β hβ => ⟨id, tendsto_id, ?_⟩) tendsto_spacing_zero
    ((contDiffOn_derivatives (hG.smooth n l) I).continuousOn.mono fun x hx => hi x hx) hA hi
  intro x y hy hx
  have hv : Vanishing β := tendsto_spacing_zero.comp hβ
  have hc := alongCenters_of_separated (K := correlations G)
    (fun m v => hG.smooth m (continuumLabel ∘ v))
    (hl β hv).1 (s := referenceSlot ∘ l) (fun i => allowed_referenceSlot _ _ _) I x y hy hx
  have hk : derivatives I (correlations G n (label ∘ (referenceSlot ∘ l))) y =
      derivatives I (G n l) y :=
    derivatives_eq_on_injective (fun w hw => symmetric_word hG.stress l hw) I hy
  rw [hk] at hc
  simp only [Function.comp_apply, coefficient_referenceSlot, Finset.prod_const_one] at hc
  refine hc.congr fun k => ?_
  exact congrArg (fun F => differences (β k) I F (x k))
    (latticeCorrelation_eq Δ B z D u ν (β k) k l).symm


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint
end
