module

public import ONModel3D.StatisticalMechanics.Susceptibility.Ray.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyInterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Twist

/-! Transverse response between two nonnegative longitudinal fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle

open StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian
open XY.Current (internalBonds mem_internal)

/-- The cross term of the transverse moment at the combined field. -/
def cross {V E : Type} [Fintype V] [Fintype E] (u v : E → V) (J : E → ℝ)
    (a b : V → ℝ) : ℝ :=
  ∑ x, ∑ y, a x * b y * Susceptibility.Ray.T u v J (a + b) x y

def start (D : Finset Site) (e : ↥(internalBonds D)) : ↥D :=
  ⟨e.val.1, (mem_internal.mp e.property).1⟩

def stop (D : Finset Site) (e : ↥(internalBonds D)) : ↥D :=
  ⟨target e.val, (mem_internal.mp e.property).2⟩

def latticeCross (D : Finset Site) (a b : ↥D → ℝ) : ℝ :=
  cross (start D) (stop D) (fun _ => betaChi) a b

/-- The field on the surviving vertices after pinning every vertex outside K. -/
def boundary (D K : Finset Site) (x : ↥K) : ℝ :=
  ∑ i : Fin 3, ((if x.val + Pi.single i 1 ∈ D \ K then betaChi else 0) +
    (if x.val - Pi.single i 1 ∈ D \ K then betaChi else 0))

def supported (D S : Finset Site) (t : ℝ) (x : ↥D) : ℝ :=
  if x.val ∈ S then t else 0

/-- A bound independent of the common strength of the two fields. -/
def UniformCross (D S T : Finset Site) (C : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → latticeCross D (supported D S t) (supported D T t) ≤ C

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle
end
