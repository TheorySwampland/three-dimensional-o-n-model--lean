module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Orthogonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Rotation.Wick

/-! Control of the pair function and the moments of one window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Rotation

section

variable {β : ℝ}

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Critical.Interaction hiding radius
open StatisticalMechanics.PhaseDiagram (SpinGroup)
open Grid (Law turn)
open scoped Topology

open Real
variable {ν : Grid.Law} {R p C N : ℝ} {m n : ℕ}

private theorem site_frame (R : ℝ) (s : Fin 3 → Bool) (x : Point 2) :
    site R (Grid.turn (Grid.Cube.frame 1 s) x) = Grid.Cube.sites 1 s (site R x) := by
  funext i
  change nearest (R * Grid.turn (Grid.Cube.frame 1 s) x i) = direction (s i) * nearest (R*x i)
  rw [Grid.Cube.coord]
  cases h : s i <;> simp [direction]

theorem pointMoment_frame (hν : Row β ν)
    (R : ℝ) (s : Fin 3 → Bool) (l : Fin n → Fin 2) (x : Config 2 n) :
    pointMoment ν R l (Grid.turn (Grid.Cube.frame 1 s) ∘ x) = pointMoment ν R l x := by
  have ht := (Grid.Cube.spin_preserving 1 s hν).integral_comp'
    (fun σ => ∏ i, (σ (site R (x i))).val (l i))
  simp only [pointMoment, spinMoment, Function.comp_apply, site_frame]
  exact congrArg (magneticUnit ν R ^ n * ·) ht

/-- The intermediate angles never change the product test. Their possible
small time projections are accounted for separately at each step. -/
theorem PlaneBound.smeared_le (hq : PlaneBound ν R N m) (h : PairBound ν R p C)
    (hν : Row β ν) (hR : 0 ≤ R) (hC : 0 < C)
    (hp : 0 < p) (hu : p < 3/4) (hN : Large p C N) (hn : (n:ℝ) ≤ 2*N)
    (hn' : n < m) (l : Fin n → Fin 2) (w : Config 2 n → ℝ)
    (hw : Measurable w) (hb : ∀ x, |w x| ≤ budget N) (g : StatisticalMechanics.PhaseDiagram.SpinGroup 3) :
    |Rotation.smeared ν R N l w g - Rotation.smeared ν R N l w 1| ≤ exp (-(N^5)) := by
  let F := Rotation.smeared ν R N l w
  have hstep (t j : Fin 3) (hij : t ≠ j) (θ : ℝ) (v : StatisticalMechanics.PhaseDiagram.SpinGroup 3) :
      |F (plane hij θ * v) - F v| ≤ exp (-(N^6)/4) :=
    (PointBound.smeared_le (hq t j hij θ)) h hν hR hC hp hu hN hn hn' l w hw hb v
  obtain ⟨a,b,c,s,he⟩ := eliminate g
  let u := plane (by decide : (0:Fin 3) ≠ 2) a * g
  let v := plane (by decide : (0:Fin 3) ≠ 1) b * u
  have h₁ : |F u - F g| ≤ exp (-(N^6)/4) := hstep 0 2 (by decide) a g
  have h₂ : |F v - F u| ≤ exp (-(N^6)/4) := hstep 0 1 (by decide) b u
  have h₃ := hstep 1 2 (by decide) c v
  have heq : F (plane (by decide : (1:Fin 3) ≠ 2) c * v) = F 1 := by
    have ht : Grid.turn (plane (by decide : (1:Fin 3) ≠ 2) c * v) = Grid.turn (Grid.Cube.frame 1 s) :=
      funext he
    unfold F Rotation.smeared
    rw [ht]
    simp only [pointMoment_frame hν]
    rfl
  rw [heq] at h₃
  refine le_trans ?_ hN.total_cost
  change |F g - F 1| ≤ _
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₁, abs_le.mp h₂, abs_le.mp h₃]

end

section

variable {β : ℝ}

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Critical.Interaction hiding radius
open StatisticalMechanics.PhaseDiagram (SpinGroup)
open Grid (Law turn)
open scoped Topology

open Real Scaling QFTInfra.Field.CorrelationFunction

variable {ν : Grid.Law} {R N : ℝ} {n m : ℕ}

variable (β) in
/-- Constants needed to integrate the estimates. The order cutoff only
enters through `PlaneBound` and the comparison with `2*N`. -/
structure Control (ν : Grid.Law) (R N : ℝ) : Prop where
  free : Row β ν
  pos : 0 < R
  pair : ∃ p C : ℝ, 0 < p ∧ p < 3/4 ∧ 0 < C ∧ Large p C N ∧ PairBound ν R p C

theorem Control.large (h : Control β ν R N) : 100 ≤ N := by
  obtain ⟨_, _, _, _, _, hl, _⟩ := h.pair
  exact hl.base

/-- Comparison of the actual moments, before adding any Gaussian noise. -/
theorem Control.read_le (h : Control β ν R N) (hq : PlaneBound ν R N m)
    (hn : (n:ℝ) ≤ 2*N) (hm : n < m) {f : Fin n → Weight}
    (hf : ∀ i, WindowBound N (f i)) (l : Fin n → Fin 2) (g : StatisticalMechanics.PhaseDiagram.SpinGroup 3) :
    |(∫ σ, ∏ i, Rotation.read ν R (Rotation.rotate g (f i)) (l i) σ ∂ν.toMeasure) -
      (∫ σ, ∏ i, Rotation.read ν R (f i) (l i) σ ∂ν.toMeasure)| ≤ exp (-(N^5)) := by
  have he := read_product ν R hf l 1
  simp only [rotate_one] at he
  rw [read_product ν R hf l g, he]
  obtain ⟨_, _, hp, hu, hC, hl, hb⟩ := h.pair
  exact (PlaneBound.smeared_le hq) hb h.free h.pos.le hC hp hu hl hn hm l (product f)
    (product_measurable hf) (fun x => (product_le hf x).trans (hl.weight_le hn)) g

/-- Arbitrary repeated sensor indices, without a restriction on their total
number apart from the magnetic order of the moment under consideration. -/
theorem Control.moments (h : Control β ν R N) (hq : PlaneBound ν R N m)
    (hm : (m:ℝ) ≤ 2*N) {I : Type*} {f : I → Weight}
    (hf : ∀ i, WindowBound N (f i)) (l : I → Fin 2) (g : StatisticalMechanics.PhaseDiagram.SpinGroup 3) :
    Chain.Report.Moments ν (fun i => Rotation.read ν R (Rotation.rotate g (f i)) (l i))
      (fun i => Rotation.read ν R (f i) (l i)) m (exp (-(N^5))) :=
  fun _ hn v => h.read_le hq ((Nat.cast_le.mpr hn.le).trans hm) hn
    (f := f ∘ v) (fun j => hf (v j)) (l ∘ v) g

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation
end
