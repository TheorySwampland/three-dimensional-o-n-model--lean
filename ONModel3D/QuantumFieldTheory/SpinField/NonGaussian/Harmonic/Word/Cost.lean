module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Word.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Word.Shift

/-! A first-difference estimate for words separated by a macroscopic gap. It permits arbitrarily many outward normal steps and uniform control of the reflected auxiliary words. -/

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

variable {j m : ℕ}

theorem cost (hν : IsFreeBoundaryState betaChi ν)
    (ht : 0 < t) (hj : t*(2:ℝ)^v ≤ 2*j+1) (hx : Scale.Gap x (t*(2:ℝ)^v))
    (hy : Scale.Gap y (t*(2:ℝ)^v))
    (hp : ∀ i, (d:ℝ)+t*(2:ℝ)^v ≤ n.ht (x i))
    (hm : ∀ i, (n.ht (y i):ℝ)+2*j+t*(2:ℝ)^v ≤ d)
    (ha : Ready ν C η t q v) (hb : Ready ν C η t (Label.flip ∘ s) v) (m : ℕ) :
    |kernel ν (2^v) (Sum.elim q s) (Sum.elim x y) -
      kernel ν (2^v) (Sum.elim q s) (Sum.elim x fun i => (-(m:ℤ)) • n.v + y i)| ≤
      2 * ((m:ℝ)/(t*(2:ℝ)^v) *
        Real.sqrt (price C η t q * price C η t (Label.flip ∘ s))) := by
  let Y := n.mirror (d-j) ∘ y
  have he (i) : (d:ℝ)+t*(2:ℝ)^v ≤ n.ht (Y i) := by
    simp only [Y,Function.comp_apply,n.ht_mirror]
    push_cast
    linarith only [hm i]
  have hu {α : Type} (f : α → Site) (hf : ∀ i, (d:ℝ)+t*(2:ℝ)^v ≤ n.ht (f i)) :
      Above n d f := fun i => by
    have hl := le_trans (le_add_of_nonneg_right
      (by positivity : 0 ≤ t*(2:ℝ)^v)) (hf i)
    exact_mod_cast hl
  have h₁ := ha n d x hx hp
  have h₂ := hb n d Y (fun i k hik => (hy i k hik).trans_eq
    ((n.mirror_isometry (d-j)).dist_eq _ _).symm) he
  refine (travel hν (hu x hp) (j := j) (hu Y he) _ _ _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hj)
    (Real.sqrt_le_sqrt (mul_le_mul h₁ h₂ (kernel_nonneg hν ..)
      ((kernel_nonneg hν ..).trans h₁))) (by positivity) (by positivity)) (by positivity)

omit [Fintype ι] in
theorem restrict_gap (hx : Scale.Gap x t) (P : ι → Prop) :
    Scale.Gap (fun i : {i // P i} => x i) t :=
  fun i j hij => hx i j fun e => hij (Subtype.ext e)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Word
end
