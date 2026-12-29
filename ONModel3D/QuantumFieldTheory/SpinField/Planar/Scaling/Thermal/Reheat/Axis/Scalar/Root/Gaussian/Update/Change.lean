module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Change
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount

/-! Sum the updates at one displacement, counting only the roots
which can see the inserted mark. The resulting changes are uniformly
integrable over the marks even for each fixed spin configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update

open Critical Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets

local notation "Ω" => SpinConfiguration 2

variable (N : Nets) (W : Grid.Window) (d : Length.Band)
    {ω : Sample} {i : Nets.Label} {S : Finset Nets.Label} {r : ℕ}

variable {M : ℝ} {k : Nets.Label}

theorem update_estimate (hc : N.Comparable) {p : ℕ} (hp : 1 ≤ p)
    (c : Part) (b : Bool) (hr : 2 * N.reach ≤ r) (hM : ∀ b, N.depth b ≤ M)
    (ha : N.anchor ω i ∈ box N.reach)
    {A : Finset Nets.Label} (hA : A ⊆ ((N.overlay W (XY.freeState d) c).update b).active ω i) :
    Estimate d r p (N.fixedCost W (XY.freeState d) r M) (price N W p * M ^ 24)
      (((N.overlay W (XY.freeState d) c).update b).read ω i A) := by
  refine read_estimate N W d hc c hp hr hM ha
    (S := ((N.cut ω i).filter fun j => j.1 = !b) ∪ A) ?_
  exact Finset.union_subset (Finset.filter_subset _ _) (hA.trans (Finset.filter_subset _ _))

theorem change_estimate (hc : N.Comparable) {p : ℕ} (hp : 1 ≤ p)
    (c : Part) (b : Bool) (hr : 2 * N.reach ≤ r) (hM : ∀ b, N.depth b ≤ M)
    (ha : N.anchor ω k = 0) (i : Nets.Label) :
    Estimate d r p
      ((if i ∈ N.cut ω k then (1 : ℝ) else 0) * (2 * N.fixedCost W (XY.freeState d) r M))
      ((if i ∈ N.cut ω k then (1 : ℝ) else 0) * (2 * (price N W p * M ^ 24)))
      (((N.overlay W (XY.freeState d) c).update b).stage.change ω i k) := by
  let U := (N.overlay W (XY.freeState d) c).update b
  change Estimate _ _ _ _ _ (if k ∈ U.active ω i then
    increment (U.read ω i) (U.active ω i) (U.rank ω) k else 0)
  by_cases hk : k ∈ U.active ω i
  · have hki : k ∈ N.cut ω i := (Finset.mem_filter.mp hk).1
    have hi := N.cut_symm hki
    have hl := N.affected_anchor ha hi
    have hs : earlier (U.active ω i) (U.rank ω) k ⊆ U.active ω i := Finset.filter_subset _ _
    rw [ite_eq_left hk,ite_eq_left hi,one_mul,one_mul,two_mul,two_mul]
    exact (update_estimate N W d hc hp c b hr hM hl (Finset.insert_subset hk hs)).sub
      (update_estimate N W d hc hp c b hr hM hl hs) hp
  · rw [ite_eq_right hk]
    have h₀ := N.fixedCost_nonneg W (XY.freeState d) r M
    have h₁ := price_pos N W p
    split <;> exact Estimate.zero (by positivity) (by positivity)

theorem changes_estimate (hc : N.Comparable) {p : ℕ} (hp : 1 ≤ p)
    (c : Part) (b : Bool) (hr : 2 * N.reach ≤ r) (hM : ∀ b, N.depth b ≤ M)
    (ω : Sample) (u : Site) :
    Estimate d r p
      (N.incidence ω b u * (2 * N.fixedCost W (XY.freeState d) r M))
      (N.incidence ω b u * (2 * (price N W p * M ^ 24)))
      (N.changes W (XY.freeState d) c b ω u) := by
  let U := (N.overlay W (XY.freeState d) c).update b
  change Estimate _ _ _ _ _
    (∑ k ∈ (N.labels ω 0).filter (fun j => j.1 = b),
      ∑ i ∈ N.labels ω (-u), U.stage.change ω i k)
  simp only [incidence,Finset.sum_mul]
  refine Estimate.sum hp fun k hk => Estimate.sum hp fun i _ =>
    change_estimate N W d hc hp c b hr hM ?_ i
  exact (N.mem_labels _ _ _).mp (Finset.mem_filter.mp hk).1


def massPrice (N : Nets) (W : Grid.Window) (p : ℕ) : ℝ :=
  Nets.capacity N.k * (2 * price N W p)

theorem massPrice_pos (p : ℕ) : 0 < massPrice N W p :=
  mul_pos (Nets.capacity_pos _) (mul_pos two_pos (price_pos N W p))

theorem uniform (hc : N.Comparable) {p : ℕ} (hp : 1 ≤ p)
    (c : Part) (b : Bool) (hr : 2 * N.reach ≤ r) (hM : ∀ b, N.depth b ≤ M)
    (ω : Sample) (u : Site) :
    Estimate d r p
      (Nets.capacity N.k * M ^ 3 * (2 * N.fixedCost W (XY.freeState d) r M))
      (massPrice N W p * M ^ 27)
      (N.changes W (XY.freeState d) c b ω u) := by
  have hL := N.fixedCost_nonneg W (XY.freeState d) r M
  have hH := price_pos N W p
  have hi := N.incidence_le hc hM ω b u
  refine (changes_estimate N W d hc hp c b hr hM ω u).mono
    (mul_le_mul_of_nonneg_right hi (by positivity)) ?_
  refine (mul_le_mul_of_nonneg_right hi (by positivity :
    0 ≤ 2 * (price N W p * M ^ 24))).trans_eq ?_
  unfold massPrice
  ring

theorem section_integrable (hc : N.Comparable) (c : Part) (b : Bool)
    (u : Site) (σ : Ω) : Integrable (fun ω => N.changes W (XY.freeState d) c b ω u σ)
      (N.palmLaw b).toMeasure := by

  have hM : ∀ b, N.depth b ≤ max (N.depth true) (N.depth false) := by
    intro b
    cases b
    · exact le_max_right _ _
    · exact le_max_left _ _
  exact Nets.section_integrable (X := fun ω => N.changes W (XY.freeState d) c b ω u)
    (N.measurable_changes W (XY.freeState d) c b u) (fun ω =>
      (uniform N W d hc le_rfl c b (r := 2 * N.reach) le_rfl hM ω u).pointwise) σ

theorem reroot (hc : N.Comparable) (c : Part) (hr : N.reach ≤ r) :
    N.common W (XY.freeState d) c true - N.common W (XY.freeState d) c false =
      shiftSum r (N.difference W (XY.freeState d) c) :=
  common_sub N W c hr fun b u _ σ => section_integrable N W d hc c b u σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update
end
