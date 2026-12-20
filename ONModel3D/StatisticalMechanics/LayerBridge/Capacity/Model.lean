module

public import ONModel3D.StatisticalMechanics.LeeYang.Profile
public import ONModel3D.StatisticalMechanics.LeeYang.Pressure
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.PlaneGenerator
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Variation

/-! Two surface sources in a finite spin system,
ising-ii/center.md, lines 20–35 and os/vector/shell.md, lines 29–44.
The source points along j and the field-free coordinate is a. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity

open Filter
open scoped Topology

open MeasureTheory LeeYang
open PhaseDiagram
open PhaseDiagram.Infrared (Generator planeGenerator)
open PhaseDiagram.Length (pole)
open scoped InnerProductSpace

variable {I E : Type*} {N : ℕ+} {a j : Fin N} {r f g : I → ℝ} {s t : ℝ}
    {H U : (I → Spin N) → ℝ}

def generator (a j : Fin N) : Generator N := planeGenerator (pole j) (pole a)

def turn (a j : Fin N) (r : I → ℝ) (t : ℝ) (σ : I → Spin N) : I → Spin N :=
  fun i => rotateSpin ((generator a j).rotation (t * r i)) (σ i)

def Fixed (a j : Fin N) (U : (I → Spin N) → ℝ) : Prop :=
  ∀ (r : I → ℝ) (t : ℝ) (σ : I → Spin N), U (turn a j r t σ) = U σ

def Changes (a j : Fin N) (r : I → ℝ) (H D : (I → Spin N) → ℝ) : Prop :=
  ∀ (t : ℝ) (σ : I → Spin N), HasDerivAt (fun z => H (turn a j r z σ)) (D (turn a j r t σ)) t

variable [Fintype E] (u v : E → I) (J : E → ℝ)

def exchange (σ : I → Spin N) : ℝ := ∑ e, J e * ⟪(σ (u e)).val,(σ (v e)).val⟫_ℝ

def current (a j : Fin N) (r : I → ℝ) (σ : I → Spin N) : ℝ :=
  ∑ e, J e * (r (u e)-r (v e)) * ⟪(σ (u e)).val,(generator a j).op (σ (v e)).val⟫_ℝ

def response (a j : Fin N) (r : I → ℝ) (σ : I → Spin N) : ℝ :=
  ∑ e, J e * (r (u e)-r (v e))^2 *
    ⟪(generator a j).op (σ (u e)).val,(generator a j).op (σ (v e)).val⟫_ℝ

def cost (r : I → ℝ) : ℝ := ∑ e, J e * (r (u e)-r (v e))^2

variable [Fintype I]

def field (j : Fin N) (f g : I → ℝ) (t s : ℝ) (U : (I → Spin N) → ℝ)
    (σ : I → Spin N) : ℝ :=
  exchange u v J σ + U σ + t * projection f j σ + s * projection g j σ

def pressure (j : Fin N) (f g : I → ℝ) (U : (I → Spin N) → ℝ) (t s : ℝ) : ℝ :=
  Real.log (partition (field u v J j f g t s U))

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity
end
