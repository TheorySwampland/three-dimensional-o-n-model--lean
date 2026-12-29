module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Neighbor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare.Mean.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Arm

/-! Magnetic readouts on the original walls can be averaged on a separate
set of larger boxes for each nonempty subtable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Neighbor

open Finset MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Gap.Report (Test)
open Equator.Window.Ramp.Budget
open Equator.Window.Ramp.Budget.Trial
open scoped BigOperators
local notation "Ω" => SpinConfiguration 2

/-- The two actual magnetic means used to generate one old reply. -/
def read (b : Length.Band) (o : Site) (l : ℕ) : Ω → Fin 2 → ℝ :=
  Compare.Mean.read b (move o (box (2 * l))) (Relay.offset o l)
    (1 / Plan.Scale.leg (XY.freeState b) l)

private theorem move_box_mono (o : Site) {l t : ℕ} (h : l ≤ t) :
    move o (box l) ⊆ move o (box t) :=
  map_subset_map.mpr (Critical.Cut.box_subset h)

private theorem neighborhood_mono {A B : Finset Site} (h : A ⊆ B) :
    neighborhood A ⊆ neighborhood B :=
  union_subset_union h (union_subset_union
    (image_mono _ (incident_mono h)) (image_mono _ (incident_mono h)))

theorem read_test {b : Length.Band} {o : Site} {l : ℕ} {θ : ℝ} (i : Fin 2)
    (h : ∀ σ, |θ * read b o l σ i| ≤ 1) :
    Test (fun σ => θ * read b o l σ i) 1 :=
  ⟨measurable_const.mul (Compare.Mean.continuous_read _ _ _ _ i).measurable, h⟩

private theorem update_read {b : Length.Band} {o : Site} {l t : ℕ} {θ : ℝ}
    (h : 2 * l ≤ t) (axis : Fin 2) (σ : Ω) :
    Energy.update b (move o (box t)) (fun τ => θ * read b o l τ axis) σ =
      θ * Compare.Mean.read b (move o (box t)) (Relay.offset o l)
        (1 / Plan.Scale.leg (XY.freeState b) l) σ axis := by
  unfold Energy.update read
  rw [integral_const_mul]
  exact congrArg (θ * ·) (Compare.Mean.read_average b (move_box_mono o h) _ _ σ axis)

variable {ι : Type*} {b : Length.Band} {μ : Measure Ω} [IsFiniteMeasure μ] {W : Finset Site}
    {o : ι → Site} {l t : ι → ℕ} {θ : ℝ}

theorem predict_bound (S : Finset ι)
    (hm : ∀ i j, Test (fun σ => θ * read b (o i) (l i) σ j) 1)
    (ht : ∀ i ∈ S, 2 * l i ≤ t i)
    (hs : ∀ i ∈ S, Energy.Stable b (move (o i) (box (t i))) μ)
    (hW : ∀ i ∈ S, Disjoint W (move (o i) (box (t i))))
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      Disjoint (neighborhood (move (o i) (box (t i)))) (neighborhood (move (o j) (box (t j)))))
    (axis : ι → Fin 2) (C : ι → ℝ)
    (hC : ∀ i ∈ S, ∀ σ, |θ * Compare.Mean.read b (move (o i) (box (t i))) (Relay.offset (o i) (l i))
      (1 / Plan.Scale.leg (XY.freeState b) (l i)) σ (axis i)| ≤ C i) :
    ∀ᵐ σ ∂μ, |Energy.predict μ W (fun τ => ∏ i ∈ S, θ * read b (o i) (l i) τ (axis i)) σ| ≤
      ∏ i ∈ S, C i := by
  let D (i : ι) := move (o i) (box (t i))
  let D₀ (i : ι) := move (o i) (box (2 * l i))
  let x (i : ι) (σ : Ω) := θ * read b (o i) (l i) σ (axis i)
  have hsmall (i : ι) (hi : i ∈ S) : D₀ i ⊆ D i := move_box_mono _ (ht i hi)
  have hF (i : ι) : Relay.offset (o i) (l i) ⊆ D₀ i :=
    (Relay.offset_subset _ _).trans (move_box_mono _ (by omega))
  have hext (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) (hij : i ≠ j) :
      (neighborhood (D j) : Set Site) ⊆ (D i : Set Site)ᶜ :=
    fun y hy hiy => disjoint_left.mp (hsep i hi j hj hij) (subset_neighborhood _ hiy) hy
  refine Energy.Neighbor.predict_bound (D := D) (x := x) S (fun i => hm i (axis i)) hs hW ?_ ?_ C ?_
  · intro i hi j hj hij σ τ he
    refine congrArg (θ * ·) (Compare.Mean.read_on_boundary b (hF j) (fun y hy => he y ?_) _ _)
    exact hext i hi j hj hij (neighborhood_mono (hsmall j hj) (mem_sdiff.mp hy).1)
  · intro i hi j hj hij σ τ he
    simp only [x, D, update_read (ht j hj)]
    refine congrArg (θ * ·) (Compare.Mean.read_on_boundary b ((hF j).trans (hsmall j hj))
      (fun y hy => he y ?_) _ _)
    exact hext i hi j hj hij (mem_sdiff.mp hy).1
  · intro i hi σ
    rw [show x i = fun τ => θ * read b (o i) (l i) τ (axis i) from rfl, update_read (ht i hi)]
    exact hC i hi σ

/-- Every subtable may use its own radii in the uniform arm estimate. -/
theorem moment_bound (htwist : Current.BoundedTwist) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (b : Length.Band) (o : ι → Site) (l : ι → ℕ) (t : Finset ι → ι → ℕ)
        (θ : ℝ) (μ : Measure Ω) [IsFiniteMeasure μ] (W : Finset Site),
        0 ≤ θ →
        (∀ i j, Test (fun σ => θ * read b (o i) (l i) σ j) 1) →
        (∀ i, 1 ≤ l i) →
        (∀ (S : Finset ι) i, i ∈ S → 2 * l i ≤ t S i) →
        (∀ (S : Finset ι) i, i ∈ S → (t S i : ℝ) * m b ≤ 1) →
        (∀ (S : Finset ι) i, i ∈ S → Energy.Stable b (move (o i) (box (t S i))) μ) →
        (∀ (S : Finset ι) i, i ∈ S → Disjoint W (move (o i) (box (t S i)))) →
        (∀ (S : Finset ι) i, i ∈ S → ∀ j ∈ S, i ≠ j →
          Disjoint (neighborhood (move (o i) (box (t S i))))
            (neighborhood (move (o j) (box (t S j))))) →
        ∀ axis : ι → Fin 2,
          Energy.Deletion.MomentBound μ W (fun i σ => θ * read b (o i) (l i) σ (axis i))
            (fun S => ∏ i ∈ S,
              θ * (K * Plan.Scale.leg (XY.freeState b) (t S i) / Plan.Scale.leg (XY.freeState b) (l i))) := by
  obtain ⟨K,hK,harm⟩ := Pilot.arm_ratio htwist
  refine ⟨K, hK, fun b o l t θ μ _ W hθ hm hl ht htemp hs hW hsep axis => ?_⟩
  refine Energy.Deletion.MomentBound.of_predict (fun i => hm i (axis i)) (fun S _ => ?_)
  refine predict_bound S hm (ht S) (hs S) (hW S) (hsep S) axis _ (fun i hi σ => ?_)
  rw [abs_mul, abs_of_nonneg hθ]
  exact mul_le_mul_of_nonneg_left (harm b (o i) (l i) (t S i) (hl i) (ht S i hi) (htemp S i hi)
    σ (axis i)) hθ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Neighbor
end
