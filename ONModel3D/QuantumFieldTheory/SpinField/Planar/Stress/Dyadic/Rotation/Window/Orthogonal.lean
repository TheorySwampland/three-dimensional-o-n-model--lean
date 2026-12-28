module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Givens

/-! # Uniform comparison in the full orthogonal group -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Critical.Interaction hiding radius
open StatisticalMechanics.PhaseDiagram (SpinGroup)
open Grid (Law turn)
open scoped Topology

open Real
variable {ν : Law} {R p C N : ℝ} {m n : ℕ}

private theorem site_frame (R : ℝ) (s : Fin 3 → Bool) (x : Point 2) :
    site R (turn (Grid.Cube.frame 1 s) x) = Grid.Cube.sites 1 s (site R x) := by
  funext i
  change nearest (R * turn (Grid.Cube.frame 1 s) x i) = direction (s i) * nearest (R*x i)
  rw [Grid.Cube.coord]
  cases h : s i <;> simp [direction]

theorem pointMoment_frame (hν : IsFreeBoundaryState betaChi ν)
    (R : ℝ) (s : Fin 3 → Bool) (l : Fin n → Fin 2) (x : Config 2 n) :
    pointMoment ν R l (turn (Grid.Cube.frame 1 s) ∘ x) = pointMoment ν R l x := by
  have ht := (Grid.Cube.spin_preserving 1 s hν).integral_comp'
    (fun σ => ∏ i, (σ (site R (x i))).val (l i))
  simp only [pointMoment, spinMoment, Function.comp_apply, site_frame]
  exact congrArg (magneticUnit ν R ^ n * ·) ht

/-- The intermediate angles never change the product test. Their possible
small time projections are accounted for separately at each step. -/
theorem PlaneBound.smeared_le (hq : PlaneBound ν R N m) (h : PairBound ν R p C)
    (hν : IsFreeBoundaryState betaChi ν) (hR : 0 ≤ R) (hC : 0 < C)
    (hp : 0 < p) (hu : p < 3/4) (hN : Large p C N) (hn : (n:ℝ) ≤ 2*N)
    (hn' : n < m) (l : Fin n → Fin 2) (w : Config 2 n → ℝ)
    (hw : Measurable w) (hb : ∀ x, |w x| ≤ budget N) (g : SpinGroup 3) :
    |smeared ν R N l w g - smeared ν R N l w 1| ≤ exp (-(N^5)) := by
  let F := smeared ν R N l w
  have hstep (t j : Fin 3) (hij : t ≠ j) (θ : ℝ) (v : SpinGroup 3) :
      |F (plane hij θ * v) - F v| ≤ exp (-(N^6)/4) :=
    (hq t j hij θ).smeared_le h hν hR hC hp hu hN hn hn' l w hw hb v
  obtain ⟨a,b,c,s,he⟩ := eliminate g
  let u := plane (by decide : (0:Fin 3) ≠ 2) a * g
  let v := plane (by decide : (0:Fin 3) ≠ 1) b * u
  have h₁ : |F u - F g| ≤ exp (-(N^6)/4) := hstep 0 2 (by decide) a g
  have h₂ : |F v - F u| ≤ exp (-(N^6)/4) := hstep 0 1 (by decide) b u
  have h₃ := hstep 1 2 (by decide) c v
  have heq : F (plane (by decide : (1:Fin 3) ≠ 2) c * v) = F 1 := by
    have ht : turn (plane (by decide : (1:Fin 3) ≠ 2) c * v) = turn (Grid.Cube.frame 1 s) :=
      funext he
    unfold F smeared
    rw [ht]
    simp only [pointMoment_frame hν]
    rfl
  rw [heq] at h₃
  refine le_trans ?_ hN.total_cost
  change |F g - F 1| ≤ _
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₁, abs_le.mp h₂, abs_le.mp h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
