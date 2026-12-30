module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Amount.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Amount.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Amount.Table

/-! The moment of one change of a paired grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets

section

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {M : ℝ} {r : ℕ}
    {ω : Sample} {i k : Nets.Label}

theorem update_estimate (hν : Row β ν) (hc : N.Comparable)
    (p : Part) (b : Bool) (hr : 2 * N.reach ≤ r) (hM : ∀ b, N.depth b ≤ M)
    (ha : N.anchor ω i ∈ box N.reach)
    {A : Finset Nets.Label} (hA : A ⊆ ((N.overlay W ν p).update b).active ω i) :
    Estimate β ν r (N.fixedCost W ν r M) (rootPrice N.k W * M ^ 24)
      (((N.overlay W ν p).update b).read ω i A) := by
  refine (Nets.read_estimate N) W hν hc p hr hM ha
    (S := ((N.cut ω i).filter fun j => j.1 = !b) ∪ A) ?_
  exact Finset.union_subset (Finset.filter_subset _ _) (hA.trans (Finset.filter_subset _ _))

theorem change_estimate (hν : Row β ν) (hc : N.Comparable)
    (p : Part) (b : Bool) (hr : 2 * N.reach ≤ r) (hM : ∀ b, N.depth b ≤ M)
    (ha : N.anchor ω k = 0) (i : Nets.Label) :
    Estimate β ν r
      ((if i ∈ N.cut ω k then (1 : ℝ) else 0) * (2 * N.fixedCost W ν r M))
      ((if i ∈ N.cut ω k then (1 : ℝ) else 0) * (2 * (rootPrice N.k W * M ^ 24)))
      (((N.overlay W ν p).update b).stage.change ω i k) := by
  let U := (N.overlay W ν p).update b
  change Estimate β _ _ _ _ (if k ∈ U.active ω i then
    increment (U.read ω i) (U.active ω i) (U.rank ω) k else 0)
  by_cases hk : k ∈ U.active ω i
  · have hki : k ∈ N.cut ω i := (Finset.mem_filter.mp hk).1
    have hi := N.cut_symm hki
    have hl := N.affected_anchor ha hi
    have hs : earlier (U.active ω i) (U.rank ω) k ⊆ U.active ω i := Finset.filter_subset _ _
    rw [ite_eq_left hk,ite_eq_left hi,one_mul,one_mul,two_mul,two_mul]
    exact ((Nets.update_estimate N) W hν hc p b hr hM hl (Finset.insert_subset hk hs)).sub
      ((Nets.update_estimate N) W hν hc p b hr hM hl hs)
  · rw [ite_eq_right hk]
    have h₀ := N.fixedCost_nonneg W ν r M
    have h₁ := rootPrice_pos W N.k
    split <;> exact Estimate.zero (by positivity) (by positivity)

theorem changes_estimate (hν : Row β ν) (hc : N.Comparable)
    (p : Part) (b : Bool) (hr : 2 * N.reach ≤ r) (hM : ∀ b, N.depth b ≤ M)
    (ω : Sample) (u : Site) :
    Estimate β ν r
      (N.incidence ω b u * (2 * N.fixedCost W ν r M))
      (N.incidence ω b u * (2 * (rootPrice N.k W * M ^ 24)))
      (N.changes W ν p b ω u) := by
  let U := (N.overlay W ν p).update b
  change Estimate β _ _ _ _
    (∑ k ∈ (N.labels ω 0).filter (fun j => j.1 = b),
      ∑ i ∈ N.labels ω (-u), U.stage.change ω i k)
  simp only [incidence,Finset.sum_mul]
  refine Estimate.sum fun k hk => Estimate.sum fun i _ =>
    (Nets.change_estimate N) W hν hc p b hr hM ?_ i
  exact (N.mem_labels _ _ _).mp (Finset.mem_filter.mp hk).1

theorem changes_uniform (hν : Row β ν) (hc : N.Comparable)
    (p : Part) (b : Bool) (hr : 2 * N.reach ≤ r) (hM : ∀ b, N.depth b ≤ M)
    (ω : Sample) (u : Site) :
    Estimate β ν r
      (capacity N.k * M ^ 3 * (2 * N.fixedCost W ν r M))
      (jointPrice N.k W * M ^ 27)
      (N.changes W ν p b ω u) := by
  have hL := N.fixedCost_nonneg W ν r M
  have hH := rootPrice_pos W N.k
  have hi := N.incidence_le hc hM ω b u
  refine ((Nets.changes_estimate N) W hν hc p b hr hM ω u).mono
    (mul_le_mul_of_nonneg_right hi (by positivity)) ?_
  refine (mul_le_mul_of_nonneg_right hi (by positivity :
    0 ≤ 2 * (rootPrice N.k W * M ^ 24))).trans_eq ?_
  unfold jointPrice
  ring

end

section

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (p : Part) (r : ℕ)
    (ω : Sample) (k : Nets.Label)

variable {ν}

theorem sum_rowError (hν : Row β ν) (hc : N.Comparable)
    (S : Finset Nets.Label) (j : ↥S) :
    (∑ i : ↥S, N.rowError W ν p r ω k S i) =
      N.localSum W ν p ω S -
        Grid.centered ν (Chain.fullRead (N.survey W ν r ω k S j) ν (N.depth k.1) p) := by
  have hs : N.localSum W ν p ω S = ∑ i : ↥S, N.localRead W ν p ω S i := by
    rw [localSum,← Finset.sum_coe_sort]
  rw [(Nets.fullRead_eq N) W hν hc,hs]
  simp only [rowError,N.row_root,Finset.sum_sub_distrib]

theorem error_split (hν : Row β ν) (hc : N.Comparable)
    (hr : 6 * N.reach ≤ r) (ha : N.anchor ω k = 0) :
    total r (N.changes W ν p k.1 ω) -
      (Grid.centered ν (Chain.fullRead (N.largeTable W ν r ω k) ν (N.depth k.1) p) -
        Grid.centered ν (Chain.fullRead (N.patchTable W ν r ω k) ν (N.depth k.1) p)) =
      N.rowError W ν p r ω k (N.enlarged ω k) (N.insertEquiv ω k none) +
        ∑ i : ↥(N.patch ω k), N.oldError W ν p r ω k i := by
  let e := N.insertEquiv ω k
  have hA := (Nets.sum_rowError N) W p r ω k hν hc (N.enlarged ω k) (e none)
  have hB := (Nets.sum_rowError N) W p r ω k hν hc (N.patch ω k)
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

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets
end
