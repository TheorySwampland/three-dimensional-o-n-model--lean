module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Scene
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Shrink

/-! Individual endpoint bounds and a dense supply of rescaled words suffice for the mixed estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open scoped Ring InnerProductSpace

variable {κ ι E P : Type*} [Fintype κ] [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : E →L[ℝ] E) (u : P → E) (c d : κ → P)

variable {r : ℝ}

def Reads (r : ℝ) : Prop := ∀ x y : P,
  Decay r fun n => ⟪u x,(scene T u c d).chain n (u y)⟫_ℝ

/-- The allowed words include an inward dilation of a dense class. -/
def Covers (T : E →L[ℝ] E) (u : P → E) : Prop :=
  ∃ m : ℕ, ∃ s : Set E, Dense s ∧ ∀ x ∈ s, ∃ p, (T^m) x = u p

variable {T u c d}

theorem Reads.column (h : Reads T u c d r) (x : ι → P) (y : P) :
    Decay r fun n => ((scene T u c d).g.prod (probe (u ∘ x)))
      ((scene T u c d).chain n (u y)) := by
  let e := Sum.elim d x
  have he : Decay r fun n => probe (u ∘ e) ((scene T u c d).chain n (u y)) :=
    Decay.column fun j => h (e j) y
  exact he.post (unpack κ ι).toContinuousLinearMap

theorem Reads.row (h : Reads T u c d r) (x : ι → P) (w : ι → ℝ) (y : P) :
    Decay r ((scene T u c d).entries (weighted (u ∘ x) w) (innerSL ℝ (u y))) := by
  let e := Sum.elim c x
  have he : Decay r fun n => ((innerSL ℝ (u y)).comp ((scene T u c d).chain n)).comp
      (synth (u ∘ e)) := by
    apply Decay.row
    intro i
    simp only [ContinuousLinearMap.comp_apply,synth_single]
    exact h y (e i)
  change Decay r (fun n => ((innerSL ℝ (u y)).comp ((scene T u c d).chain n)).comp
    (((synth (u ∘ c)).comp (gram u c d)⁻¹ʳ).coprod (weighted (u ∘ x) w)))
  rw [combine_input]
  exact he.pre _

theorem Reads.observed [CompleteSpace E] (h : Reads T u c d r) (ht : Symmetric T)
    (hc : Covers T u) (x : ι → P) (w : ι → ℝ) :
    (scene T u c d).Observed (weighted (u ∘ x) w) (probe (u ∘ x)) r := by
  obtain ⟨m,s,hs,hc⟩ := hc
  apply Mark.observed_of_power ht hs m
  intro z hz
  obtain ⟨y,hy⟩ := hc z hz
  have hy' : ((scene T u c d).T^m) z = u y := hy
  rw [hy']
  exact ⟨h.column x y,h y y,h.row x w y⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
