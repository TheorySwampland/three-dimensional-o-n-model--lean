module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Incidence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Choice

/-!
# Effect of a marked insertion

Both subplans are taken inside the same clipped table. The resulting
bound is charged only when the old root can see the marked label.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {M : ℝ} {r : ℕ}
    {ω : Sample} {i k : Label}

theorem affected_anchor (ha : N.anchor ω k = 0) (hi : i ∈ N.cut ω k) :
    N.anchor ω i ∈ box N.reach := by
  simpa only [ha, sub_zero] using N.near (N.mem_cut.mp hi)

theorem update_estimate (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (p : Part) (b : Bool) (hr : 2 * N.reach ≤ r) (hM : ∀ b, N.depth b ≤ M)
    (ha : N.anchor ω i ∈ box N.reach)
    {A : Finset Label} (hA : A ⊆ ((N.overlay W ν p).update b).active ω i) :
    Estimate ν r (N.fixedCost W ν r M) (rootPrice N.k W * M ^ 24)
      (((N.overlay W ν p).update b).read ω i A) := by
  refine N.read_estimate W hν hc p hr hM ha
    (S := ((N.cut ω i).filter fun j => j.1 = !b) ∪ A) ?_
  exact Finset.union_subset (Finset.filter_subset _ _) (hA.trans (Finset.filter_subset _ _))

theorem change_estimate (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (p : Part) (b : Bool) (hr : 2 * N.reach ≤ r) (hM : ∀ b, N.depth b ≤ M)
    (ha : N.anchor ω k = 0) (i : Label) :
    Estimate ν r
      ((if i ∈ N.cut ω k then (1 : ℝ) else 0) * (2 * N.fixedCost W ν r M))
      ((if i ∈ N.cut ω k then (1 : ℝ) else 0) * (2 * (rootPrice N.k W * M ^ 24)))
      (((N.overlay W ν p).update b).stage.change ω i k) := by
  let U := (N.overlay W ν p).update b
  change Estimate _ _ _ _ (if k ∈ U.active ω i then
    increment (U.read ω i) (U.active ω i) (U.rank ω) k else 0)
  by_cases hk : k ∈ U.active ω i
  · have hki : k ∈ N.cut ω i := (Finset.mem_filter.mp hk).1
    have hi := N.cut_symm hki
    have hl := N.affected_anchor ha hi
    have hs : earlier (U.active ω i) (U.rank ω) k ⊆ U.active ω i := Finset.filter_subset _ _
    rw [ite_eq_left hk,ite_eq_left hi,one_mul,one_mul,two_mul,two_mul]
    exact (N.update_estimate W hν hc p b hr hM hl (Finset.insert_subset hk hs)).sub
      (N.update_estimate W hν hc p b hr hM hl hs)
  · rw [ite_eq_right hk]
    have h₀ := N.fixedCost_nonneg W ν r M
    have h₁ := rootPrice_pos W N.k
    split <;> exact Estimate.zero (by positivity) (by positivity)

theorem changes_estimate (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (p : Part) (b : Bool) (hr : 2 * N.reach ≤ r) (hM : ∀ b, N.depth b ≤ M)
    (ω : Sample) (u : Site) :
    Estimate ν r
      (N.incidence ω b u * (2 * N.fixedCost W ν r M))
      (N.incidence ω b u * (2 * (rootPrice N.k W * M ^ 24)))
      (N.changes W ν p b ω u) := by
  let U := (N.overlay W ν p).update b
  change Estimate _ _ _ _
    (∑ k ∈ (N.labels ω 0).filter (fun j => j.1 = b),
      ∑ i ∈ N.labels ω (-u), U.stage.change ω i k)
  simp only [incidence,Finset.sum_mul]
  refine Estimate.sum fun k hk => Estimate.sum fun i _ =>
    N.change_estimate W hν hc p b hr hM ?_ i
  exact (N.mem_labels _ _ _).mp (Finset.mem_filter.mp hk).1

def jointPrice (k : ℕ) (W : Grid.Window) : ℝ :=
  capacity k * (2 * rootPrice k W)

theorem jointPrice_pos (k : ℕ) : 0 < jointPrice k W :=
  mul_pos (capacity_pos k) (mul_pos two_pos (rootPrice_pos W k))

theorem changes_uniform (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (p : Part) (b : Bool) (hr : 2 * N.reach ≤ r) (hM : ∀ b, N.depth b ≤ M)
    (ω : Sample) (u : Site) :
    Estimate ν r
      (capacity N.k * M ^ 3 * (2 * N.fixedCost W ν r M))
      (jointPrice N.k W * M ^ 27)
      (N.changes W ν p b ω u) := by
  have hL := N.fixedCost_nonneg W ν r M
  have hH := rootPrice_pos W N.k
  have hi := N.incidence_le hc hM ω b u
  refine (N.changes_estimate W hν hc p b hr hM ω u).mono
    (mul_le_mul_of_nonneg_right hi (by positivity)) ?_
  refine (mul_le_mul_of_nonneg_right hi (by positivity :
    0 ≤ 2 * (rootPrice N.k W * M ^ 24))).trans_eq ?_
  unfold jointPrice
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
