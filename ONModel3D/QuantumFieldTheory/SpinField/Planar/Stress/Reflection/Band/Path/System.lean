module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Path.Double
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Model

/-! Each free interior site has two coordinates sharing one weakening parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path

open Classical

open StatisticalMechanics MeasureTheory
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open Construction.WallGate
variable {Ω S T : Finset Site}

abbrev Node (Ω : Finset Site) := Fin 2 × ↥Ω
abbrev Bond (Ω : Finset Site) := Fin 2 × ↥(internalBonds Ω)

def angle (S T : Finset Site) (u : Pattern 2 Ω) (x : Node Ω) : ℝ :=
  if x.2.val ∈ S ∪ T then 1 else |(u x.2).val x.1|

def avg (S T : Finset Site) (p : Node Ω → ℝ) (F : (Node Ω → ℝ) → ℝ) : ℝ :=
  ∫ u : Pattern 2 Ω, F (fun x => p x * angle S T u x) ∂reference 2 Ω

def shrink (S T : Finset Site) (x : Node Ω) (t : ℝ) (p : Node Ω → ℝ) (y : Node Ω) : ℝ :=
  if y = x ∨ (y.2 = x.2 ∧ x.2.val ∉ S ∪ T) then t * p y else p y

def density (S T : Finset Site) (x : Node Ω) (t : ℝ) : ℝ :=
  if x.2.val ∈ S ∪ T then 1 else t

theorem continuous_angle (S T : Finset Site) (x : Node Ω) :
    Continuous (fun u : Pattern 2 Ω => angle S T u x) := by
  by_cases hx : x.2.val ∈ S ∪ T
  · simp only [angle, ite_eq_left hx]
    exact continuous_const
  · simp only [angle, ite_eq_right hx]
    exact ((EuclideanSpace.proj x.1).continuous.comp (continuous_apply x.2).subtypeVal).abs

theorem continuous_input (S T : Finset Site) (p : Node Ω → ℝ) :
    Continuous (fun u : Pattern 2 Ω => fun x => p x * angle S T u x) :=
  continuous_pi fun x => continuous_const.mul (continuous_angle S T x)

def graph (M : Model Ω S T) : Network (Node Ω) (Bond Ω) where
  left := fun e => (e.1, M.start e.1 e.2)
  right := fun e => (e.1, M.stop e.1 e.2)

def rate (M : Model Ω S T) : Bond Ω → ℝ := fun e => M.base e.1 e.2

structure Legal (S T : Finset Site) (p : Node Ω → ℝ) : Prop where
  bound : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1
  same : ∀ (x : ↥Ω), x.val ∉ S ∪ T → ∀ i j : Fin 2, p (i,x) = p (j,x)

def sum (M : Model Ω S T) (p : Node Ω → ℝ) (l : List (Node Ω × Node Ω)) : ℝ :=
  avg S T p fun u => (graph M).partition ((graph M).rates (rate M) u) l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path
end
