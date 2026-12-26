module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Split.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Network
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Box
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Definition

/-! Weights on the box of squared radii at fixed external data. The normalizer uses uniform shares. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Split

open MeasureTheory LeeYang PhaseDiagram Finset
open Moderate.Coupling (tableSum tableSum_pos complement integral_complement)
open Moderate.Exchange (tableRatio tableGain one_le_tableRatio continuous_tableRatio)
open scoped unitInterval

variable {V E : Type} [Fintype V] [Fintype E] {d : V → ℝ} {u v : E → V} {J s : E → ℝ}
  {f g : (V → ℝ) → ℝ}

def mass (d : V → ℝ) (f : (V → ℝ) → ℝ) := ∫ q, f (x d q)

def density (d : V → ℝ) (f : (V → ℝ) → ℝ) (w : V → ℝ) :=
  f w / ((∏ i, d i) * mass d f)

def law (d : V → ℝ) (f : (V → ℝ) → ℝ) : Measure (V → ℝ) :=
  (volume.restrict (Set.Icc 0 d)).withDensity fun w => ENNReal.ofReal (density d f w)

def plus (u v : E → V) (J s : E → ℝ) (d w : V → ℝ) :=
  base u v J d w * tableRatio u v J s w

def minus (u v : E → V) (J s : E → ℝ) (d w : V → ℝ) :=
  plus u v J s d (d - w)

def force (u v : E → V) (J : E → ℝ) (d : V → ℝ) (s : ℝ) (w : V → ℝ) :=
  base u v J d w * Real.exp (s * ∑ i, w i)

/-- The four-axis sector at one fixed choice of the external data. -/
structure Box (d : V → ℝ) : Prop where
  pos : ∀ i, 0 < d i
  small : d ≤ 1

structure Weight (d : V → ℝ) (f : (V → ℝ) → ℝ) : Prop where
  cont : Continuous f
  pos : ∀ w ∈ Set.Icc 0 d, 0 < f w

omit [Fintype V] in
theorem x_cont (d : V → ℝ) : Continuous (x d) := by
  unfold x; fun_prop

omit [Fintype V] in
theorem Box.mem (h : Box d) (q : V → I) : x d q ∈ Set.Icc 0 d := by
  exact ⟨fun i => mul_nonneg (h.pos i).le (q i).property.1,
    fun i => mul_le_of_le_one_right (h.pos i).le (q i).property.2⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Split
end
