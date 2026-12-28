module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Strip.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Strip.Width

/-! The entire change at a face costs the information in a single
bounded-width block, divided by its number of translates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Strip.Face

open StatisticalMechanics MeasureTheory NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Layer (rect cmi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {A : ℝ}
    {U B : Finset Site} {n m k p M : ℕ} {out : Bool} (d : Face)

@[expose] def Fits (n M : ℕ) : Prop :=
  ∀ i, i ≠ d.axis → d.edge.2 i - d.edge.1 i + 1 ≤ (M:ℤ)*n + 2*n

theorem width (hw : d.Fits n M) (hp : p ≤ n) :
    Width n (M+2) Finset.univ (d.limits 1 p 0) := by
  intro x hx i
  rw [ite_eq_left (Finset.mem_univ _),Nat.cast_add,Nat.cast_ofNat,add_mul,mul_add]
  obtain ⟨hl,hu,hr⟩ := d.mem_limits.mp hx
  by_cases hi : i = d.axis
  · subst i
    have he : 0 ≤ (M:ℤ)*n := by positivity
    cases hb : d.pos <;> simp [limits,height,hb] at hl hu ⊢ <;> omega
  have he := hw i hi
  have hv := hr i hi
  simp [limits,hi]
  omega


theorem increment (hν : IsFreeBoundaryState betaChi ν)
    (hA : 0 < A) (hc : White.Predict.Budget.Bound ν n 9 A)
    (hw : d.Fits n M) (hm : 1 ≤ m) (hp : m*k ≤ n)
    (h : d.Local n out U) (hb : Disjoint B (d.guard (4*n))) :
    cmi ν U (d.slab k) B ≤ ((M:ℝ)+2)^3 * A / m := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hm),mul_comm]
  refine (d.telescope hν h hb hp).trans ?_
  obtain ⟨K,hK,he⟩ := d.core_shape n out
  have hh := d.remote_disjoint n U B
  have hI : (Finset.univ : Finset (Fin 3)).card = 3 := by simp
  have ht := Strip.cost hc hA (d.remote n U B) Finset.univ K (by omega)
    (d.limits 1 (m*k) 0) (d.width hw hp)
    (hh.mono_right (d.slab_subset (by omega))) (by rw [he]; exact hh.mono_right (d.core_subset ..))
    (fun _ hx => hh.mono_right (d.shelter hp hx))
  rw [he,hI,Nat.cast_add,Nat.cast_ofNat] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Strip.Face
