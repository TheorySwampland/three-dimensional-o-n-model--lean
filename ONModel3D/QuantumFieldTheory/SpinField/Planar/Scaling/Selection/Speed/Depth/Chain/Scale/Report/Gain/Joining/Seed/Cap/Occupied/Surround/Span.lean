module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse.Word

/-! Span of all ordinary words whose insertion points lie strictly outside the inversion sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround

open Network Network.Flow Network.Flow.Mark Spherical
open QFTInfra.Foundation (Point)
open Reverse (Outside product)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {c : Point 2} {r d b : ℝ}
    {n m : ℕ} {x y : Mark.Space ℝ} {u : Fin n → Leg} {w : Network.Flow.Family}

def FreeWord (c : Point 2) (r : ℝ) : Set (Mark.Space ℝ) :=
  {x | ∃ n : ℕ, ∃ u : Fin n → Leg, (∀ i, Outside c r (u i)) ∧ product u = x}

def supported (c : Point 2) (r : ℝ) : Submodule ℝ (Mark.Space ℝ) :=
  Submodule.span ℝ (FreeWord c r)

theorem product_mem (hu : ∀ i, Outside c r (u i)) : product u ∈ supported c r :=
  Submodule.subset_span ⟨_,u,hu,rfl⟩

theorem one_mem : (1 : Mark.Space ℝ) ∈ supported c r := by
  let u : Fin 0 → Leg := Fin.elim0
  simpa only [product,Finset.prod_of_isEmpty] using
    product_mem (c := c) (r := r) (u := u) (fun i => Fin.elim0 i)

theorem token_mem {i : Leg} (h : Outside c r i) : token ℝ i ∈ supported c r := by
  have hu := product_mem (u := fun _ : Fin 1 => i) fun _ => h
  simpa [product] using hu

theorem FreeWord.mul (hx : x ∈ FreeWord c r) (hy : y ∈ FreeWord c r) :
    x * y ∈ FreeWord c r := by
  obtain ⟨n,u,hu,rfl⟩ := hx
  obtain ⟨m,v,hv,rfl⟩ := hy
  refine ⟨n+m,Fin.append u v,?_,?_⟩
  · intro i
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hu i
    | right i => rw [Fin.append_right]; exact hv i
  rw [product,Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  rfl

theorem mul_mem (hx : x ∈ supported c r) (hy : y ∈ supported c r) :
    x * y ∈ supported c r := by
  refine Submodule.span_induction (p := fun x _ => x*y ∈ supported c r) ?_
    (by rw [zero_mul]; exact (supported c r).zero_mem)
    (fun x y _ _ hx hy => by rw [add_mul]; exact (supported c r).add_mem hx hy)
    (fun a x _ hx => by rw [smul_mul_assoc]; exact (supported c r).smul_mem a hx) hx
  intro x hx
  exact Submodule.span_induction (p := fun y _ => x*y ∈ supported c r)
    (fun _ hy => Submodule.subset_span (FreeWord.mul hx hy))
    (by rw [mul_zero]; exact (supported c r).zero_mem)
    (fun a b _ _ ha hb => by rw [mul_add]; exact (supported c r).add_mem ha hb)
    (fun a b _ hb => by rw [mul_smul_comm]; exact (supported c r).smul_mem a hb) hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround
end
