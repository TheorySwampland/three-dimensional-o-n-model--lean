module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Insert.Same
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Basic

/-! Linear combinations and further insertions preserve agreement on
permutation-invariant functions of the two lists. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

theorem sum_insertAt (i : Site) (c : Bool) (V : Vector) (f : Term → ℝ) :
    sum (insertAt i c V) f = sum V (fun u => f (insert i c u)) := by
  simp only [insertAt, sum_act, sum_pure]

namespace Same

variable {U V W Z : Vector}

theorem add (h : Same U V) (g : Same W Z) : Same (U + W) (V + Z) := by
  intro f hf
  rw [sum_add, sum_add, h f hf, g f hf]

theorem sub (h : Same U V) (g : Same W Z) : Same (U - W) (V - Z) := by
  intro f hf
  rw [sum_sub, sum_sub, h f hf, g f hf]

theorem smul (h : Same U V) (c : ℝ) : Same (c • U) (c • V) := by
  intro f hf
  rw [sum_smul, sum_smul, h f hf]

theorem act {I : Type} {φ ψ : I → Vector} (w : I →₀ ℝ) (h : ∀ i ∈ w.support, Same (φ i) (ψ i)) :
    Same (Cloud.act φ w) (Cloud.act ψ w) := by
  intro f hf
  rw [sum_act, sum_act]
  exact Finset.sum_congr rfl fun i hi => congrArg (w i * ·) (h i hi f hf)

theorem insertAt (h : Same U V) (i : Site) (c : Bool) :
    Same (Cloud.insertAt i c U) (Cloud.insertAt i c V) := by
  intro f hf
  rw [sum_insertAt, sum_insertAt]
  exact h _ fun hp hn => hf (.cons _ hp) (.cons _ hn)

theorem raise (h : Same U V) (w : Replica.Free.Dose) :
    Same (Cloud.raise w U) (Cloud.raise w V) :=
  act w fun i _ => (h.insertAt i true).add (h.insertAt i false)

end Same
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
