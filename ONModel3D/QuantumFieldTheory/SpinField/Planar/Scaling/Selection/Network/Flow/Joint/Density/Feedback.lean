module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Convolve

/-! Sum the first-cut recursion. A point insertion with no integrated source gives a homogeneous mode by the same recursion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Finset Module
open scoped Classical

variable {J ι : Type} [CommRing J] [Algebra ℝ J]
    {a b : ℕ → J} {s t : J}

open scoped Matrix

variable [Fintype ι] [FiniteDimensional ℝ J]
    {p q : ℕ → ι → J} {P Q : ι → J}

theorem Sums.feedback (ha : Sums a s) (hb : Sums b t)
    (hp : ∀ i, Sums (fun n => p n i) (P i))
    (hq : ∀ i, Sums (fun n => q n i) (Q i))
    (h : ∀ n, a n = b n + ∑ j ∈ range n, ∑ i, p j i * q (n-(j+1)) i) :
    s = t + P ⬝ᵥ Q := by
  have hc := Sums.sum univ fun i _ => (hp i).convolve (hq i)
  refine ha.unique ((hb.add hc).congr fun n => ?_)
  rw [h]
  exact congrArg (_ + ·) Finset.sum_comm

omit [FiniteDimensional ℝ J] in
theorem Sums.mat {κ : Type} (A : Matrix κ ι J)
    (hp : ∀ i, Sums (fun n => p n i) (P i)) (i : κ) :
    Sums (fun n => (A *ᵥ p n) i) ((A *ᵥ P) i) :=
  Sums.sum univ fun j _ => (hp j).left (A i j)

omit [FiniteDimensional ℝ J] in
theorem Sums.vec {κ : Type} (A : Matrix ι κ J)
    (hp : ∀ i, Sums (fun n => p n i) (P i)) (i : κ) :
    Sums (fun n => (p n ᵥ* A) i) ((P ᵥ* A) i) :=
  Sums.sum univ fun j _ => (hp j).right (A j i)

theorem Sums.constant (h : Sums a s) {c : J} (h₀ : ∀ n, c = a n + ∑ i ∈ range n, b i)
    (hb : Sums b t) : c = t := by
  refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℝ _).mp fun μ => ?_)
  have hc := ((h μ).summable.tendsto_atTop_zero.add (hb μ).tendsto_sum_nat)
  have he : Filter.Tendsto (fun _ : ℕ => μ c) Filter.atTop (nhds (0 + μ t)) :=
    hc.congr' (Filter.Eventually.of_forall fun n => by rw [h₀ n,map_add,map_sum])
  rw [map_sub,sub_eq_zero]
  exact (tendsto_nhds_unique tendsto_const_nhds he).trans (zero_add _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
