module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Unit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Approximation in the lattice reflected square identifies its limit
with the squared norm of the vector represented by the probe readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Topology InnerProductSpace

local notation "Ω" => SpinConfiguration 2

theorem negative.square_nonneg {X : Ω → ℝ} (hX : negative X) (b : Length.Band) :
    0 ≤ square b X := by
  obtain ⟨hc,T,hT,ht⟩ := hX
  have h := schwarz_form b (W := X) (Z := fun _ => 1) (A := ∅) hT (by simp)
    hc continuous_const ht (fun _ _ _ => rfl)
  simpa only [one_mul,integral_const,probReal_univ,one_smul,mul_one,square] using
    (sq_nonneg _).trans h

variable {S : LatticeFamily} {Q : FieldLaw 2} {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {X : ℕ → Ω → ℝ} {f : Probe → ℂ}

theorem measured.square_limit (h : measured b a z X f) (hR : Realization S b a z Q)
    (hS : IsRawField S) (B : Scalar.Reflection Q) (hn : ∀ᶠ k in atTop, negative (X k))
    (hd : ∀ ε > (0:ℝ), ∃ c : Probe →₀ ℝ, ∀ᶠ k in atTop,
      square (b k) (X k - polynomial (a k) (z k) c) ≤ ε)
    {v : B.Space} (hv : v ∈ (Submodule.span ℂ (Set.range B.vector)).topologicalClosure)
    (hf : ∀ p, ⟪v,B.vector p⟫_ℂ = f p) :
    Tendsto (fun k => square (b k) (X k)) atTop (𝓝 (‖v‖^2)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε' : 0 < ε/4 := div_pos hε (by norm_num)
  obtain ⟨c,hc⟩ := hd (ε/4) hε'
  let V := Finsupp.linearCombination ℂ B.vector (lift c)
  have hcap : Captured S Q f c (Real.sqrt (ε/4)) := by
    refine ⟨b,a,z,X,hR,h,hn,fun η hη => hc.mono fun k hk => hk.trans ?_⟩
    rw [Real.sq_sqrt hε'.le]
    exact le_add_of_nonneg_right hη.le
  have hv' : ‖v - V‖^2 ≤ ε/4 := by
    rw [← Real.sq_sqrt hε'.le]
    exact pow_le_pow_left₀ (norm_nonneg _) (hcap.distance hS (Real.sqrt_nonneg _) hv hf) 2
  have he : ⟪v,V⟫_ℂ = Finsupp.linearCombination ℂ f (lift c) := by
    simp only [V,lift,map_sum,Finsupp.linearCombination_single,inner_sum,inner_smul_right,
      hf,smul_eq_mul]
  have hlim := measured.expand h hR hS B hn c
  have heq : ‖V‖^2 - 2 * (Finsupp.linearCombination ℂ f (lift c)).re =
      ‖v-V‖^2 - ‖v‖^2 := by
    rw [norm_sub_sq (𝕜 := ℂ),RCLike.re_to_complex,he]
    ring
  change Tendsto _ atTop (𝓝 (‖V‖^2 - 2 * (Finsupp.linearCombination ℂ f (lift c)).re)) at hlim
  rw [heq] at hlim
  filter_upwards [Metric.tendsto_nhds.mp hlim (ε/4) hε',hc,hn,
    polynomial_negative z c hR.fine] with k hk hk' hx hy
  let E := square (b k) (X k - polynomial (a k) (z k) c)
  have hE : 0 ≤ E := (hx.sub hy).square_nonneg (b k)
  change E ≤ ε/4 at hk'
  have hdist : |E - square (b k) (X k) - (‖v-V‖^2 - ‖v‖^2)| < ε/4 := by
    simpa only [Real.dist_eq] using hk
  obtain ⟨hl,hu⟩ := abs_lt.mp hdist
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith only [hu,hE,hv',hε],
    by linarith only [hl,hk',sq_nonneg ‖v-V‖,hε]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice
end
