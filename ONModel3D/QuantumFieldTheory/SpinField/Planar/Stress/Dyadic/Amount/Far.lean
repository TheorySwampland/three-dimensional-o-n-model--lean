module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Error

/-!
# Direct comparison at roots far from the inserted mark

At a distant root the local change vanishes. Compare the two full
tables there directly, so that the only missing report is the marked
one. This also treats roots next to the edge of the enlarged table.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (p : Part) (r : ℕ)
    (ω : Sample) (k : Label)

/-- Labels after insertion, with the same priority order as before. -/
abbrev enlarged : Finset Label := insert k (N.patch ω k)

def oldEntry : ↥(N.patch ω k) ↪ ↥(N.enlarged ω k) :=
  ⟨fun i => ⟨i.val,Finset.mem_insert_of_mem i.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun j : ↥(N.enlarged ω k) => j.val) h)⟩

private theorem far_coverage (i : ↥(N.patch ω k)) (hi : i.val ∉ N.cut ω k)
    (j : ↥(N.enlarged ω k)) (hj : j.val ∈ N.cut ω i) :
    j ∈ Set.range (N.oldEntry ω k) := by
  have hjk : j.val ≠ k := by
    intro h
    rw [h] at hj
    exact hi (N.cut_symm hj)
  exact ⟨⟨j.val,Finset.mem_of_mem_insert_of_ne j.property hjk⟩,rfl⟩

theorem far_trim (i : ↥(N.patch ω k)) (hi : i.val ∉ N.cut ω k) :
    Trim (N.row W ν r ω k (N.enlarged ω k) (N.oldEntry ω k i))
      (N.row W ν r ω k (N.patch ω k) i) (N.oldEntry ω k) (100 * N.depth k.1) := by
  refine ⟨rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl,?_⟩
  intro j hj
  have he := (N.row_coverage W ν r ω k (N.enlarged ω k) (N.oldEntry ω k i) j).mp hj
  exact N.far_coverage ω k i hi j
    ((N.range_includeFocus ω (N.enlarged ω k) (N.oldEntry ω k i) j).mp he)

def rowError (S : Finset Label) (i : ↥S) : Observable :=
  N.localRead W ν p ω S i -
    Grid.centered ν (Grid.root ν (N.depth k.1) p (N.row W ν r ω k S i))

def farError (i : ↥(N.patch ω k)) : ℝ :=
  ∫ σ, |Grid.root ν (N.depth k.1) p
      (N.row W ν r ω k (N.enlarged ω k) (N.oldEntry ω k i)) σ -
    Grid.root ν (N.depth k.1) p (N.row W ν r ω k (N.patch ω k) i) σ| ∂ν.toMeasure

def oldError (i : ↥(N.patch ω k)) : Observable :=
  N.rowError W ν p r ω k (N.enlarged ω k) (N.oldEntry ω k i) -
    N.rowError W ν p r ω k (N.patch ω k) i

def oldCost (i : ↥(N.patch ω k)) : ℝ :=
  if i.val ∈ N.cut ω k then
    N.discrepancy W ν p r ω k (N.enlarged ω k) (N.oldEntry ω k i) +
      N.discrepancy W ν p r ω k (N.patch ω k) i
  else N.farError W ν p r ω k i

def splitCost : ℝ :=
  2 * (N.discrepancy W ν p r ω k (N.enlarged ω k) (N.insertEquiv ω k none) +
    ∑ i : ↥(N.patch ω k), N.oldCost W ν p r ω k i)

theorem far_eq (i : ↥(N.patch ω k)) (hi : i.val ∉ N.cut ω k) :
    N.oldError W ν p r ω k i =
      Grid.centered ν (Grid.root ν (N.depth k.1) p
        (N.row W ν r ω k (N.patch ω k) i)) -
      Grid.centered ν (Grid.root ν (N.depth k.1) p
        (N.row W ν r ω k (N.enlarged ω k) (N.oldEntry ω k i))) := by
  have he : N.enlarged ω k ∩ N.cut ω i = N.patch ω k ∩ N.cut ω i := by
    ext j
    by_cases h : j = k
    · subst j
      simp [show k ∉ N.cut ω i from mt N.cut_symm hi]
    · simp [enlarged,h]
  rw [oldError,rowError,rowError,localRead,localRead]
  rw [show (N.oldEntry ω k i).val = i.val from rfl,he,sub_sub_sub_cancel_left]

variable {ν}

theorem sum_rowError (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (S : Finset Label) (j : ↥S) :
    (∑ i : ↥S, N.rowError W ν p r ω k S i) =
      N.localSum W ν p ω S -
        Grid.centered ν (Chain.fullRead (N.survey W ν r ω k S j) ν (N.depth k.1) p) := by
  have hs : N.localSum W ν p ω S = ∑ i : ↥S, N.localRead W ν p ω S i := by
    rw [localSum,← Finset.sum_coe_sort]
  rw [N.fullRead_eq W hν hc,hs]
  simp only [rowError,N.row_root,Finset.sum_sub_distrib]

theorem error_split (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (hr : 6 * N.reach ≤ r) (ha : N.anchor ω k = 0) :
    total r (N.changes W ν p k.1 ω) -
      (Grid.centered ν (Chain.fullRead (N.largeTable W ν r ω k) ν (N.depth k.1) p) -
        Grid.centered ν (Chain.fullRead (N.patchTable W ν r ω k) ν (N.depth k.1) p)) =
      N.rowError W ν p r ω k (N.enlarged ω k) (N.insertEquiv ω k none) +
        ∑ i : ↥(N.patch ω k), N.oldError W ν p r ω k i := by
  let e := N.insertEquiv ω k
  have hA := N.sum_rowError W p r ω k hν hc (N.enlarged ω k) (e none)
  have hB := N.sum_rowError W p r ω k hν hc (N.patch ω k)
    ⟨_, (N.patch_nonempty ω k).choose_spec⟩
  rw [← e.sum_comp (N.rowError W ν p r ω k (N.enlarged ω k)),Fintype.sum_option] at hA
  unfold oldError
  rw [Finset.sum_sub_distrib,← add_sub_assoc]
  change _ =
    (N.rowError W ν p r ω k (N.enlarged ω k) (e none) +
      ∑ j : ↥(N.patch ω k), N.rowError W ν p r ω k (N.enlarged ω k) (e (some j))) - _
  rw [hA,hB,N.total_eq W ν p hr ha]
  unfold largeTable patchTable enlarged e
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
