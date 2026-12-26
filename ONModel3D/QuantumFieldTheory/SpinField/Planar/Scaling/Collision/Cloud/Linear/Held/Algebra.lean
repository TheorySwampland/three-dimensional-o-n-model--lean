module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear

/-! The finite vectors held inside a given region form a real subspace.
Cancellation can only shrink the support. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

variable {A B : Set Site} {U V : Vector}

theorem held.zero : held A 0 := by simp [held]

theorem held.mono (h : held A U) (hab : A ⊆ B) : held B U :=
  fun u hu => ⟨fun x hx => hab ((h u hu).1 x hx), fun y hy => hab ((h u hu).2 y hy)⟩

theorem held.add (h : held A U) (g : held A V) : held A (U + V) :=
  fun u hu => (Finset.mem_union.mp (Finsupp.support_add hu)).elim (h u) (g u)

theorem held.sub (h : held A U) (g : held A V) : held A (U - V) :=
  fun u hu => (Finset.mem_union.mp (Finsupp.support_sub hu)).elim (h u) (g u)

theorem held.neg (h : held A U) : held A (-U) :=
  fun u hu => h u (by rwa [Finsupp.support_neg] at hu)

theorem held.smul (h : held A U) (c : ℝ) : held A (c • U) :=
  fun u hu => h u (Finsupp.support_smul hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
