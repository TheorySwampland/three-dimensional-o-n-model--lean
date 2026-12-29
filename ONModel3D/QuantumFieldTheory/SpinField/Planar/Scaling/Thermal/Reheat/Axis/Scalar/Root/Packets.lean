module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Square

/-! The accuracy of the magnetic approximation need not be uniform
in the limiting law. Each row determines the same continuum diagonal
norm, so a lattice diagonal argument gives continuity along the orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Rule

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Stress (position)
open NonGaussian.Harmonic.Pair (axisPoint)
open Contact (innerRadius project ScalarTest)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

open Plate.Lattice (square polynomial)
open scoped InnerProductSpace

variable {S : LatticeFamily} {K : Set (FieldLaw 2)} {D η c C : ℝ} (d : Rule S K D)

/-- Reflected second-moment approximation by a finite magnetic word
polynomial, with the polynomial chosen separately on each sequence. -/
def Visible : Prop :=
  ∀ (x : K) (b : ℕ → Length.Band) (a z : ℕ → Spacing), Realization S b a z x →
    ∀ i j, ∀ ε > (0:ℝ), ∃ p : Probe →₀ ℝ, ∀ᶠ k in atTop,
      square (b k) (behind (a k) (d.table (b k) (a k) (z k) i j) -
        polynomial (a k) (z k) p) ≤ ε

variable [FirstCountableTopology K] (hS : IsRawField S) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hK : K ⊆ family S)

include hS hg hη hc hK in
theorem continuous_reading (i j : Fin 3) (p : Probe) :
    Continuous fun x : K => Plate.reading (d.tensor x x.property) i j 1 p := by
  let V (b : Length.Band) (a z : Spacing) :=
    ((∫ σ, behind a (d.table b a z i j) σ * Plate.Lattice.value a z p σ
      ∂(XY.freeState b).toMeasure : ℝ) : ℂ)
  refine continuous_of_rows (V := V) hS hg hη hc hK ?_
  intro x b a z hw
  exact (d.samples x x.property b a z hw).unit_measured hw.fine i j p

include hS hg hη hc hK in
theorem packets (hd : d.Visible) (B : ∀ Q ∈ K, Reflection Q) :
    Plate.Packets B d.tensor D := by
  intro i j
  let f (x : K) := Plate.reading (d.tensor x x.property) i j 1
  let M (x : K) := B x x.property
  have hb (x : K) : Bounded (M x).vector (f x) D := by
    obtain ⟨b,a,z,hw⟩ := hK x.property
    have hu := (d.samples x x.property b a z hw).captured hw i j
    have hz : Plate.Lattice.lift 0 = 0 := by simp [Plate.Lattice.lift]
    simpa only [hz,map_zero,inner_zero_left,sub_zero] using hu.bound hS (M x) d.positive.le
  choose Y hy hδ he using fun x => (hb x).exists d.positive.le
  refine ⟨Y,?_,hδ,he⟩
  refine Plate.Approximable.of_continuous (Plate.continuous_gram hS hg hη hc hK B) hy ?_ ?_
  · intro p
    exact (d.continuous_reading hS hg hη hc hK i j p).congr fun x => (he x p).symm
  · let V (b : Length.Band) (a z : Spacing) := square b (behind a (d.table b a z i j))
    refine continuous_of_rows (V := V) hS hg hη hc hK ?_
    intro x b a z hw
    have hm := d.samples x x.property b a z hw
    have hn := (hm.unit_bound hw.fine i j).mono fun _ ht => ht.1
    exact Plate.Lattice.measured.square_limit (hm.unit_measured hw.fine i j) hw hS (M x)
      hn (hd x b a z hw i j) (hy x) (he x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Rule
end
