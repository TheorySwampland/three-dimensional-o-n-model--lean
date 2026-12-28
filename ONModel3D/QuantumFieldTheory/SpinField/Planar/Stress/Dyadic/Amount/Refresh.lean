module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Profile

/-!
# Integrability of the refreshed replacement error

During refresh the table subtypes are kept fixed. Only the arguments
of the signals change. This avoids any appeal to a pointwise
information estimate for a given height configuration.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (p : Part)
    (r : ℕ) (ω : Sample) (k : Label) (a : Bool)

def differenceAt (S : Finset Label) (i : ↥S) (T : Finset Label) (j : ↥T) : ℝ :=
  ∫ σ, |Grid.root ν (N.depth k.1) p (N.row W ν r ω k S i) σ -
    Grid.root ν (N.depth k.1) p (N.row W ν r ω k T j) σ| ∂ν.toMeasure

def layerError (S : Finset Label) (i : ↥S) (T : Finset Label) (j : ↥T) (η : Height.Label) : ℝ :=
  ∫ σ, |Grid.root ν (N.depth k.1) p (N.layerRow W ν r ω k a S i η) σ -
    Grid.root ν (N.depth k.1) p (N.layerRow W ν r ω k a T j η) σ| ∂ν.toMeasure

theorem differenceAt_replace (S : Finset Label) (i : ↥S) (T : Finset Label) (j : ↥T)
    (η : Height.Label) :
    N.differenceAt W ν p r (replaceHeight a ω η) k S i T j =
      N.layerError W ν p r ω k a S i T j η := by
  simp only [differenceAt,N.row_replaceHeight,layerError]

private theorem discrepancy_eq (S : Finset Label) (i : ↥S) {T : Finset Label}
    (ht : N.focus ω S i = T) (j : ↥T) (hj : j.val = i.val) :
    N.discrepancy W ν p r ω k S i = N.differenceAt W ν p r ω k S i T j := by
  subst T
  rw [show j = N.own ω S i from Subtype.ext hj]
  rfl

def layerDiscrepancy (S : Finset Label) (i : ↥S) : Height.Label → ℝ :=
  N.layerError W ν p r ω k a S i (N.focus ω S i) (N.own ω S i)

theorem discrepancy_replace (S : Finset Label) (i : ↥S) (η : Height.Label) :
    N.discrepancy W ν p r (replaceHeight a ω η) k S i =
      N.layerDiscrepancy W ν p r ω k a S i η := by
  rw [N.discrepancy_eq W ν p r _ k S i (N.focus_replaceHeight ω a S i η)
    (N.own ω S i) rfl,N.differenceAt_replace]
  rfl

private theorem split_eq_fixed {T : Finset Label} (ht : N.patch ω k = T) :
    N.splitCost W ν p r ω k =
      2 * (N.discrepancy W ν p r ω k (insert k T) ⟨k,Finset.mem_insert_self _ _⟩ +
        ∑ i : ↥T, if i.val ∈ N.cut ω k then
          N.discrepancy W ν p r ω k (insert k T)
            ⟨i.val,Finset.mem_insert_of_mem i.property⟩ +
          N.discrepancy W ν p r ω k T i
        else N.differenceAt W ν p r ω k (insert k T)
          ⟨i.val,Finset.mem_insert_of_mem i.property⟩ T i) := by
  subst T
  rfl

def layerOldCost (i : ↥(N.patch ω k)) (η : Height.Label) : ℝ :=
  if i.val ∈ N.cut ω k then
    N.layerDiscrepancy W ν p r ω k a (N.enlarged ω k) (N.oldEntry ω k i) η +
      N.layerDiscrepancy W ν p r ω k a (N.patch ω k) i η
  else N.layerError W ν p r ω k a (N.enlarged ω k) (N.oldEntry ω k i) (N.patch ω k) i η

theorem splitCost_replace (η : Height.Label) :
    N.splitCost W ν p r (replaceHeight a ω η) k =
      2 * (N.layerDiscrepancy W ν p r ω k a (N.enlarged ω k)
        (N.insertEquiv ω k none) η +
        ∑ i : ↥(N.patch ω k), N.layerOldCost W ν p r ω k a i η) := by
  rw [N.split_eq_fixed W ν p r _ k (N.patch_replaceHeight a ω η k)]
  simp only [N.discrepancy_replace,N.cut_replaceHeight,N.differenceAt_replace]
  rfl

variable {ν r ω k a}

theorem layerError_integrable (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (r : ℕ) (ω : Sample) (k : Label) (a : Bool)
    (S : Finset Label) (i : ↥S) (T : Finset Label) (j : ↥T) :
    Integrable (N.layerError W ν p r ω k a S i T j) Height.law.toMeasure :=
  ((N.layer_root_integrable W r ω k a S i hν hc p).sub
    (N.layer_root_integrable W r ω k a T j hν hc p)).abs.integral_prod_left

theorem layerDiscrepancy_integrable (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (r : ℕ) (ω : Sample) (k : Label) (a : Bool) (S : Finset Label) (i : ↥S) :
    Integrable (N.layerDiscrepancy W ν p r ω k a S i) Height.law.toMeasure :=
  N.layerError_integrable W p hν hc r ω k a S i (N.focus ω S i) (N.own ω S i)

theorem layerOldCost_integrable (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (r : ℕ) (ω : Sample) (k : Label) (a : Bool) (i : ↥(N.patch ω k)) :
    Integrable (N.layerOldCost W ν p r ω k a i) Height.law.toMeasure := by
  unfold layerOldCost
  by_cases hi : i.val ∈ N.cut ω k
  · simp only [ite_eq_left hi]
    exact (N.layerDiscrepancy_integrable W p hν hc r ω k a _ (N.oldEntry ω k i)).add
      (N.layerDiscrepancy_integrable W p hν hc r ω k a _ i)
  · simp only [ite_eq_right hi]
    exact N.layerError_integrable W p hν hc r ω k a _ (N.oldEntry ω k i) _ i

variable {p}

theorem integrable_splitCost (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (p : Part) (r : ℕ) (ω : Sample) (k : Label) (a : Bool) :
    Integrable (fun η => N.splitCost W ν p r (replaceHeight a ω η) k) Height.law.toMeasure := by
  simp only [N.splitCost_replace]
  exact ((N.layerDiscrepancy_integrable W p hν hc r ω k a _ (N.insertEquiv ω k none)).add
    (integrable_finsetSum _ fun i _ =>
      N.layerOldCost_integrable W p hν hc r ω k a i)).const_mul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
