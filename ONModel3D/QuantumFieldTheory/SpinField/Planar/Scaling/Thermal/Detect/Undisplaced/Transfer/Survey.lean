module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Survey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Posterior.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Seminorm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Amount.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Amount.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Amount.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Change

/-! The distance of two surveys and its change under a small motion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Chain.Table

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Chain Stress.Fixed.Construction.Mesh.Chain.Table

section

variable {β : ℝ}

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Posterior Matrix ProbabilityTheory

variable {I K : Type} [Fintype I] [Fintype K]
    {ν : Grid.Law} {S : I × Fin 2 → Observable} {T : K × Fin 2 → Observable}
    {V : I → Chain.Label → Fin 2 → Observable} {W : K → Chain.Label → Fin 2 → Observable}
    {r : ℕ} {L : ℝ}

variable (β) in
/-- Total variation cost of switching to the actual Gibbs prior. -/
def boundaryDistance (ν : Grid.Law) (r : ℕ) (S : I × Fin 2 → Observable)
    (V : I → Chain.Label → Fin 2 → Observable) (i : I) (b : Chain.Label) : ℝ :=
  ∫ p, tvDist (scoreLaw ν S V i b p) (Posterior.wallLaw β (box (r - 1)) S V i b p)
    ∂ν.toMeasure.prod (Grid.noise I)

theorem wallScore_cost (hν : Row β ν)
    (hS : ∀ u, IsBoundedObservable (S u)) (hV : ∀ i b j, IsBoundedObservable (V i b j))
    (r : ℕ) (i : I) (b : Chain.Label) (hL : 0 < L) :
    wallReading β ν (noiseScore ν S V i b) r ≤
      L * boundaryDistance β ν r S V i b + 2 * speedSq ν V i b / L := by
  have hS' := fun u => (hS u).1
  have hV' := fun i b j => (hV i b j).1
  have hi := fun j => (hV i b j).integrable ν
  have hd := (noiseScore_zero hS' hV' hi).1.sub
    (Posterior.wallScore_integrable hν (box (r - 1)) hS hV i b)
  exact (Posterior.noiseScore_wall_le hν hS' hV' hi hd).trans
    (Posterior.wallScore_gap hν (box (r - 1)) hS hV i b hL)

variable (β) in
/-- No deterministic classification by near or far is required. -/
def changeDistance (ν : Grid.Law) (r : ℕ) (e : Option K ≃ I)
    (S : I × Fin 2 → Observable) (V : I → Chain.Label → Fin 2 → Observable)
    (T : K × Fin 2 → Observable) (W : K → Chain.Label → Fin 2 → Observable)
    (j : K) (b : Chain.Label) : ℝ :=
  min (eraseDistance ν e S V T W j b)
    (boundaryDistance β ν r S V (e (some j)) b + boundaryDistance β ν r T W j b)

omit [Fintype I] in
private theorem speed_nonneg (ν : Grid.Law)
    (V : I → Chain.Label → Fin 2 → Observable) (i : I) (b : Chain.Label) : 0 ≤ speedSq ν V i b :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem change_cost (hν : Row β ν)
    (hS : ∀ u, IsBoundedObservable (S u)) (hV : ∀ i b j, IsBoundedObservable (V i b j))
    (hT : ∀ u, IsBoundedObservable (T u)) (hW : ∀ i b j, IsBoundedObservable (W i b j))
    (r : ℕ) (e : Option K ≃ I) (j : K) (b : Chain.Label) (hL : 0 < L) :
    wallReading β ν (scoreChange e ν S V T W (some j) b) r ≤
      L * changeDistance β ν r e S V T W j b +
      2 * (speedSq ν V (e (some j)) b + speedSq ν W j b) / L := by
  have hS' := fun u => (hS u).1
  have hV' := fun i b j => (hV i b j).1
  have hT' := fun u => (hT u).1
  have hW' := fun i b j => (hW i b j).1
  have hi := fun k => (hV (e (some j)) b k).integrable ν
  have hj := fun k => (hW j b k).integrable ν
  rw [scoreChange, changeDistance, mul_min_of_nonneg _ _ hL.le, ← min_add_add_right]
  refine le_min ?_ ?_
  · refine (Posterior.far_change hν r hS' hV' hT' hW' hi hj).trans
      ((noiseScore_erase e hS hV hT hW j b hL).trans (add_le_add le_rfl ?_))
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (add_nonneg (speed_nonneg ..) (speed_nonneg ..)) one_le_two) hL.le
  · refine ((preservesWall_state hν r).sub_le (noiseScore_zero hS' hV' hi).1
      (noiseScore_zero hT' hW' hj).1).trans ?_
    refine (add_le_add (wallScore_cost hν hS hV r (e (some j)) b hL)
      (wallScore_cost hν hT hW r j b hL)).trans_eq ?_
    ring

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Chain.Table
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets

section

variable {β : ℝ}

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {ω : Sample} {k : Nets.Label}
    {p : Part} {r : ℕ} {R E F L : ℝ}

variable (β) in
/-- The weighted variation of the old rows when inserting the marked point. -/
def affineChange (ν : Grid.Law) (r : ℕ) (p : Part) (ω : Sample) (k : Nets.Label) : ℝ :=
  let T := N.largeTable W ν r ω k
  let U := N.patchTable W ν r ω k
  Chain.Table.affineCost U.pos (polarization p)
    (Chain.Table.changeDistance β ν r (N.insertEquiv ω k) T.signal T.velocity U.signal U.velocity)

theorem speed_bound (hν : Row β ν) (hc : N.Comparable)
    (r : ℕ) (p : Part) (ω : Sample) (k : Nets.Label) :
    let T := N.largeTable W ν r ω k
    let U := N.patchTable W ν r ω k
    Chain.Table.affineCost U.pos (polarization p)
      (Chain.Table.speedCost ν (N.insertEquiv ω k) T.velocity U.velocity) ≤
        speedPrice N.k W * N.depth k.1 ^ 4 := by
  let T := N.largeTable W ν r ω k
  let U := N.patchTable W ν r ω k
  have h₀ := zero_le_one.trans (N.depth_one k.1)
  have hb := zero_le_one.trans (budget_one W N.k)
  have hs : N.patch ω k ⊆ insert k (N.patch ω k) := Finset.subset_insert _ _
  have hv := ((Nets.survey_regular N) W hν hc r ω k _ T.root).velocity
  have hw := ((Nets.survey_regular N) W hν hc r ω k _ U.root).velocity
  have h := Chain.Table.affineSpeed (N.insertEquiv ω k) p
    (N.survey_pos W ν r hs U.root) hb hv hw
  have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((Grid.card_le_dimension _).trans (N.patch_dimension hc hs)) (by norm_num : (0:ℝ) ≤ 9))
        (by positivity : 0 ≤ 500 * N.depth k.1))
      (by positivity : 0 ≤ 8 * budget N.k W)
  refine h.trans (hh.trans_eq ?_)
  unfold speedPrice
  ring

theorem changes_integrable (hν : Row β ν) (hc : N.Comparable)
    (hr : 2 * N.reach ≤ r) (p : Part) (b : Bool) (ω : Sample) :
    Integrable (total r (N.changes W ν p b ω)) ν.toMeasure :=
  integrable_finsetSum' _ fun u _ =>
    ((Nets.changes_estimate N) W hν hc p b hr (fun t => N.depth_le hc t b) ω u).integrable

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Chain.Table

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Chain Stress.Fixed.Construction.Mesh.Chain.Table

section

variable {β : ℝ}

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Posterior Matrix

variable {I K : Type} [Fintype I] [Fintype K]
    {ν : Grid.Law} {x : I → Point 2} {y : K → Point 2}
    {S : I × Fin 2 → Observable} {T : K × Fin 2 → Observable}
    {V : I → Chain.Label → Fin 2 → Observable} {W : K → Chain.Label → Fin 2 → Observable}
    {r : ℕ} {E L : ℝ} {X : Observable}

theorem change_affine (e : Option K ≃ I) (A : Tensor) (hν : Row β ν)
    (hz : x (e none) = 0) (hy : ∀ j, y j = x (e (some j)))
    (hS : ∀ u, IsBoundedObservable (S u)) (hV : ∀ i b j, IsBoundedObservable (V i b j))
    (hT : ∀ u, IsBoundedObservable (T u)) (hW : ∀ i b j, IsBoundedObservable (W i b j))
    (hX : Integrable X ν.toMeasure)
    (he : (∫ σ, |X σ - (positionAverage x ν S V (affineJet A) σ -
      positionAverage y ν T W (affineJet A) σ)| ∂ν.toMeasure) ≤ E)
    (r : ℕ) (hL : 0 < L) :
    wallReading β ν X r ≤ E +
      (L * affineCost y A (changeDistance β ν r e S V T W) + affineCost y A (speedCost ν e V W) / L) := by
  rw [← affineCost_combine]
  exact position_change_centered e A hν hz hy
    (fun u => (hS u).1) (fun i b j => (hV i b j).1)
    (fun u => (hT u).1) (fun i b j => (hW i b j).1)
    (fun i b j => (hV i b j).integrable ν) (fun i b j => (hW i b j).integrable ν)
    hX he (fun j b => change_cost hν hS hV hT hW r e j (0,b) hL)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Chain.Table
end
