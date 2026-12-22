module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Word.Diagonal

/-! Move the entire lower side of a cut in the outward normal direction. Both reflected diagonal words stay on the original lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Word

open Filter MeasureTheory ProbabilityTheory Threshold Dipole
open StatisticalMechanics.PhaseDiagram
open XY (evaluation)
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 Normal shift)
open scoped ComplexConjugate Topology
variable {ι κ : Type} [Fintype ι] [Fintype κ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {q : ι → Label} {s : κ → Label} {x : ι → Site} {y : κ → Site} {R v : ℕ}
    {n : Normal} {d : ℤ} {C t η : ℝ}

def splitSites (n : Normal) (P : ι → Prop) [DecidablePred P] (a : ℤ) (x : ι → Site) :=
  fun i => if P i then x i else a • n.v + x i

theorem use_cut (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (q : ι → Label) (P : ι → Prop) [DecidablePred P] (x : ι → Site) :
    kernel ν R q x =
      kernel ν R (Sum.elim (fun i : {a // P a} => q i) (fun i : {a // ¬P a} => q i))
        (Sum.elim (fun i => x i) (fun i => x i)) := by
  rw [kernel_eq,kernel_eq]
  exact integral_congr_ae (Filter.Eventually.of_forall fun σ => by
    dsimp only
    rw [read_sum,read_cut ν R q x P])

theorem travel (hν : IsFreeBoundaryState betaChi ν) {j : ℕ}
    (hx : Above n d x) (hy : Above n d (n.mirror (d-j) ∘ y))
    (R m : ℕ) (q : ι → Label) (s : κ → Label) :
    |kernel ν R (Sum.elim q s) (Sum.elim x y) -
      kernel ν R (Sum.elim q s) (Sum.elim x fun i => (-(m:ℤ)) • n.v + y i)| ≤
      2 * ((m:ℝ)/(2*j+1) * Real.sqrt (diagonal ν R n d q x *
        diagonal ν R n d (Label.flip ∘ s) (n.mirror (d-j) ∘ y))) := by
  let Y := n.mirror (d-j) ∘ y
  have hu : n.mirror (d-j) ∘ Y = y := by funext i; exact n.mirror_mirror _ _
  have hv : n.mirror (d-↑(j+m)) ∘ Y = (fun i => (-(m:ℤ)) • n.v + y i) := by
    funext i
    unfold Y
    rw [Function.comp_apply,Function.comp_apply,Normal.mirror_comp,
      show d-↑(j+m)-(d-j) = -(m:ℤ) by omega]
  have hf : Label.flip ∘ (Label.flip ∘ s) = s := by
    funext i
    simp only [Function.comp_apply]
    cases s i <;> rfl
  have hb (b : Bool) := compare hν hx hy q (Label.flip ∘ s) R j m b
  conv_lhs => rw [← hf,joined,joined,add_sub_add_comm]
  rw [two_mul]
  have hh := add_le_add (hb true) (hb false)
  unfold Y at hu hv
  rw [hu,hv] at hh
  exact (abs_add_le ..).trans hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Word
end
