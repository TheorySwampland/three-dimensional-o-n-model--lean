module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Far

/-!
# Splitting the replacement error into near and far contributions

Near roots need two local comparisons. Each distant root uses only
one comparison across the deletion of the inserted report. This
keeps the reference region around the marker intact at the outer edge.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

private def Size (ν : Grid.Law) (X : Observable) (A : ℝ) : Prop :=
  Integrable X ν.toMeasure ∧ (∫ σ, |X σ| ∂ν.toMeasure) ≤ 2 * A

private theorem size_sub {ν : Grid.Law} {X Y : Observable} {A B : ℝ}
    (h : Size ν X A) (g : Size ν Y B) : Size ν (X - Y) (A + B) := by
  refine ⟨h.1.sub g.1,(integral_mono (h.1.sub g.1).abs (h.1.abs.add g.1.abs)
    (fun σ => abs_sub _ _)).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add h.1.abs g.1.abs,mul_add]
  exact add_le_add h.2 g.2

private theorem size_add {ν : Grid.Law} {X Y : Observable} {A B : ℝ}
    (h : Size ν X A) (g : Size ν Y B) : Size ν (X + Y) (A + B) := by
  have hg : Size ν (-Y) B := ⟨g.1.neg,by simpa only [Pi.neg_apply,abs_neg] using g.2⟩
  simpa only [sub_neg_eq_add] using size_sub h hg

private theorem size_sum {ν : Grid.Law} {I : Type} [Fintype I]
    {X : I → Observable} {A : I → ℝ}
    (h : ∀ i, Size ν (X i) (A i)) : Size ν (∑ i, X i) (∑ i, A i) := by
  have hi := integrable_finsetSum' Finset.univ fun i _ => (h i).1
  have hi' (i : I) (_ : i ∈ Finset.univ) := (h i).1.abs
  refine ⟨hi,(integral_mono hi.abs (integrable_finsetSum _ hi') ?_).trans ?_⟩
  · intro σ
    simp only [Finset.sum_apply]
    exact Finset.abs_sum_le_sum_abs _ _
  · rw [integral_finsetSum _ hi',Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (h i).2

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r : ℕ} {ω : Sample} {k : Label}
    {S : Finset Label}

private theorem size_row (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (p : Part) (hr : 6 * N.reach ≤ r) (ha : N.anchor ω k = 0)
    (hs : S ⊆ N.larger.cut ω k) (i : ↥S) :
    Size ν (N.rowError W ν p r ω k S i) (N.discrepancy W ν p r ω k S i) := by
  rw [rowError,N.localRead_eq W hν p hr ha hs]
  exact centered_difference (N.row_integrable W hν hc p r ω k S i)
    (N.row_integrable W hν hc p r ω k (N.focus ω S i) (N.own ω S i))

private theorem size_old (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (p : Part) (hr : 6 * N.reach ≤ r) (ha : N.anchor ω k = 0) (i : ↥(N.patch ω k)) :
    Size ν (N.oldError W ν p r ω k i) (N.oldCost W ν p r ω k i) := by
  rw [oldCost]
  by_cases hi : i.val ∈ N.cut ω k
  · rw [ite_eq_left hi]
    exact size_sub (N.size_row W hν hc p hr ha (N.patch_subset ω k) (N.oldEntry ω k i))
      (N.size_row W hν hc p hr ha (S := N.patch ω k) (Finset.filter_subset _ _) i)
  · rw [ite_eq_right hi,N.far_eq W ν p r ω k i hi]
    exact centered_difference
      (N.row_integrable W hν hc p r ω k (N.enlarged ω k) (N.oldEntry ω k i))
      (N.row_integrable W hν hc p r ω k (N.patch ω k) i)

theorem total_split_le (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable) (p : Part)
    (hr : 6 * N.reach ≤ r) (ha : N.anchor ω k = 0) :
    let F := Chain.fullRead (N.largeTable W ν r ω k) ν (N.depth k.1) p
    let G := Chain.fullRead (N.patchTable W ν r ω k) ν (N.depth k.1) p
    (∫ σ, |total r (N.changes W ν p k.1 ω) σ -
      (Grid.centered ν F σ - Grid.centered ν G σ)| ∂ν.toMeasure) ≤
      N.splitCost W ν p r ω k := by
  have h := size_add (N.size_row W hν hc p hr ha (N.patch_subset ω k) (N.insertEquiv ω k none))
    (size_sum (N.size_old W hν hc p hr ha))
  rw [← N.error_split W p r ω k hν hc hr ha] at h
  exact h.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
