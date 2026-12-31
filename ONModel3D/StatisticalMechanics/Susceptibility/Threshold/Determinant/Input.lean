module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Local
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Separate
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Wall
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Reading

/-! Common lattice data for the determinant and the separated-kernel limit.
The insertion is moved before taking its prediction. The volume in the
remote estimate can depend on the mesh and on the fixed outer box size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant

open Filter Synchronous PhaseDiagram Direction
open Decay.Tensor (corner)
open scoped Topology

structure Shifted (F : ℕ → Frame) (R d : ℕ → ℕ) (X : ℕ → Reading) : Prop where
  sizes : Tendsto (fun i => (d i : ℝ) / R i) atTop (𝓝 0)
  support : ∀ᶠ i in atTop, DependsOn (X i) (box (d i) : Set Site)
  move : ∀ᶠ i in atTop, ∀ y : Point, (F i).X y = Line.moveBy (corner (R i) y) (X i)

structure Remote (β : ℝ) (F : ℕ → Frame) (R : ℕ → ℕ) : Prop where
  outside : ∀ B : ℕ, ∀ᶠ i in atTop, DependsOn (F i).Y (box (B * R i) : Set Site)ᶜ
  bound : ∀ᶠ B : ℕ in atTop, ∃ (n : ℕ) (C : ℝ), 64 ≤ n ∧ 0 ≤ C ∧
    ∀ᶠ i in atTop, ∃ Λ : Finset Site, box (B * R i) ⊆ Λ ∧
      ∀ V : Reading, DependsOn V (box (B * R i) : Set Site) →
        |(F i).ell β V| ≤ C * moment (XY.freeLaw β Λ) n V

variable {β : ℝ} {F : ℕ → Frame} {R d : ℕ → ℕ} {X : ℕ → Reading}

theorem Shifted.inside (h : Shifted F R d X) (hr : Tendsto R atTop atTop)
    {J : ℕ} (hJ : 1 ≤ J) (y : Point) :
    ∀ᶠ i in atTop, DependsOn ((F i).X y) (Grid.interior (R i) J y : Set Site) := by
  have ht : ∀ᶠ i in atTop, ‖(0:Site)‖ ≤ (R i:ℝ) / (2*J) :=
    .of_forall fun i => by rw [norm_zero]; positivity
  filter_upwards [h.support, h.move, Grid.eventually_inside hJ hr h.sizes ht y] with i hi hm ha
  rw [add_zero] at ha
  rw [hm]
  intro σ τ he
  exact hi fun x hx => he _ (ha ((mem_move _ _).mpr hx))

theorem Remote.exterior (h : Remote β F R) (hr : Tendsto R atTop atTop)
    {J : ℕ} (hJ : 1 ≤ J) (y : Point) :
    ∀ᶠ i in atTop, DependsOn (F i).Y (Grid.interior (R i) J y : Set Site)ᶜ := by
  obtain ⟨B,hB⟩ := exists_nat_gt (‖y‖ + 4)
  filter_upwards [h.outside B, hr.eventually_ge_atTop J] with i hi hi'
  apply hi.mono
  intro x hx hmem
  exact hx (Grid.interior_inside hB.le hJ hi' (subset_neighborhood _ hmem))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant
end
