module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Neutral
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Quadratic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring

/-! Two charges at one site against two opposite charges at another. The
inequality for equal charges in a weak source of the opposite charge gives
`μ(Y_i Z_i Y_k Z_k) ≤ μ(Z_i Z_k)^2` in a field outside the plane,
phase-diagram/infinite.md, (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane

open MeasureTheory LeeYang PhaseDiagram Filter
open LayerBridge.Capacity (exchange)
open scoped Topology ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {p q c : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ}

open Classical in
/-- A source of the opposite charge at one site, with a field along `c`. -/
def source (p q c : Fin N) (h : I → ℝ) (k : I) (s : ℝ) : Axis I N → ℝ :=
  coeffField q (fun i l => if l = c then h i else 0) +
    (s • beam (Pi.single k 1 : I → ℝ) p + (-s) • beam (Pi.single k 1 : I → ℝ) q)

theorem signal_source (hpq : p ≠ q) (hcq : c ≠ q) (h : I → ℝ) (k : I) (s : ℝ)
    (σ : I → Spin N) :
    signal q (source p q c h k s) σ =
      (projection h c σ : ℂ) + (s : ℂ) * conj (anticharge p q (σ k)) := by
  classical
  have hf : linearField q (fun i l => if l = c then h i else 0) σ = projection h c σ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single c (fun l _ hl => by simp [hl])
      (fun hc => absurd (Finset.mem_erase.mpr ⟨hcq, Finset.mem_univ _⟩) hc)]
    simp
  rw [source, signal_add, signal_add, signal_coeffField, hf, signal_smul, signal_smul,
    signal_projection, signal_projection, projection_single, projection_single]
  simp only [phase, ite_true, ite_eq_right hpq, anticharge, map_sub, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_neg]
  ring

omit [Fintype I] in
theorem source_none (h : I → ℝ) (k : I) (s : ℝ) : source p q c h k s none = 1 := by
  simp [source, coeffField]

omit [Fintype I] in
theorem source_cone (hpq : p ≠ q) (hcp : c ≠ p) (h : I → ℝ) (k : I) {s : ℝ}
    (hs : 0 ≤ s) (i : I) :
    |source p q c h k s (some (i,q))| ≤ source p q c h k s (some (i,p)) := by
  classical
  by_cases hi : i = k
  · simp [source, coeffField, beam_some, hpq, hpq.symm, hcp.symm, hi, abs_of_nonneg hs]
  · simp [source, coeffField, beam_some, hpq, hpq.symm, hcp.symm, hi]

/-- The inequality of the two charges in a weak opposite source. -/
theorem source_concave (hJ : ∀ e, 0 ≤ J e) (hpq : p ≠ q) (hcp : c ≠ p) (hcq : c ≠ q)
    (h : I → ℝ) (i k : I) {s : ℝ} (hs : 0 ≤ s) :
    let W (σ : I → Spin N) : ℂ := (Real.exp (exchange u v J σ + projection h c σ) : ℂ)
    let w (σ : I → Spin N) := anticharge p q (σ i)
    let z (σ : I → Spin N) := (s : ℂ) * conj (anticharge p q (σ k))
    ((∫ σ, w σ * (w σ * (W σ * Complex.exp (z σ))) ∂prior I N) *
      ∫ σ, W σ * Complex.exp (z σ) ∂prior I N).re ≤
        ((∫ σ, w σ * (W σ * Complex.exp (z σ)) ∂prior I N) *
          ∫ σ, w σ * (W σ * Complex.exp (z σ)) ∂prior I N).re := by
  classical
  intro W w z
  have hc := (charged_exchange (N := N) u v hJ hpq.symm).concave hpq.symm
    (x := source p q c h k s) (source_none h k s) (source_cone hpq hcp h k hs) (Pi.single i 1)
  have hw (σ : I → Spin N) : signal q (null q p (Pi.single i 1 : I → ℝ)) σ = w σ := by
    rw [signal_null hpq.symm, projection_single, projection_single]
    rfl
  have hW (σ : I → Spin N) : weight q (source p q c h k s) (exchange u v J) σ =
      W σ * Complex.exp (z σ) := by
    rw [weight, signal_source hpq hcq, Complex.exp_add, ← mul_assoc, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul, ← Real.exp_add]
  simpa only [hw, hW] using hc

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane
end
