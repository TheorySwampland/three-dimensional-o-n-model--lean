module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Average.Background

/-! Translation of windowed words. In the free state a common lattice shift of all windows and fixed sites leaves a word unchanged. A finite box inherits this up to an arbitrarily small error when it is large. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Harmonic (Label value kernel)
open Harmonic.Spatial (point)
open scoped Topology
variable {κ l : Type} [Fintype κ] [Fintype l] {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {n L : ℕ} {p : κ → Point 2 → ℝ} {q : κ ⊕ l → Label} {M : ℝ}

theorem product_shift (q : κ → Label) (x : κ → Site) (e : Site) (z : Site → Circle) :
    Harmonic.product q x (fun i => z (e+i)) = Harmonic.product q (fun k => e+x k) z := by
  have h (y : κ → Site) (w : Site → Circle) : Harmonic.product q y w = ∏ k, Label.atom (y k) (q k) w :=
    map_prod (XY.Current.evalHom w) _ _
  rw [h,h]
  refine Finset.prod_congr rfl fun k _ => ?_
  cases q k <;> rfl

theorem value_shift (hν : IsFreeBoundaryState betaChi ν) (q : κ → Label) (x : κ → Site) (e : Site) :
    value ν q (fun k => e+x k) = value ν q x := by
  have hc : Continuous fun σ : SpinConfiguration 2 =>
      XY.re (Harmonic.product q x fun i => XY.point (σ i)) :=
    XY.continuous_re.comp ((map_continuous (Harmonic.product q x)).comp
      (continuous_pi fun i => XY.point.continuous.comp (continuous_apply i)))
  have h := integral_translate e ν hc
  rw [(translationInvariant_iff _).mp (state_of_free hν).stationary e] at h
  change _ = ∫ σ, XY.re (Harmonic.product q x fun i => XY.point (σ i)) ∂ν.toMeasure
  rw [h]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  exact congrArg XY.re (product_shift q x e fun i => XY.point (σ i)).symm

/-- A common shift of the windows and of the fixed sites. -/
theorem smear_shift (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) (p : κ → Point 2 → ℝ)
    (q : κ ⊕ l → Label) (z : l → Site) (e : Site) :
    smear ν n (fun k Y => p k (Y-point n e)) q (fun i => e+z i) = smear ν n p q z := by
  rw [smear,smear,← (Equiv.addLeft fun _ : κ => e).tsum_eq]
  congr 1
  refine tsum_congr fun x => ?_
  have hx : Sum.elim ((Equiv.addLeft fun _ : κ => e) x) (fun i => e+z i) = fun j => e+Sum.elim x z j := by
    funext j
    cases j <;> rfl
  rw [integrand,integrand,kernel,kernel,hx,value_shift hν]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Harmonic.Spatial.point_sub]
  exact congrArg (p k ∘ point n) (add_sub_cancel_left e (x k))

/-- The shifted reading and the original one agree in large boxes. -/
theorem reading_shift [DecidableEq κ] (hν : IsFreeBoundaryState betaChi ν) (hp : ∀ k, Bump (p k) M L)
    (z₀ : l → Site) (e : Site) {L' : ℕ} (hp' : ∀ k, Bump (fun Y => p k (Y-point n e)) M L')
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ Λ : Finset Site in atTop, ∀ z z' : l → ↥Λ, (∀ i, (z i).val = z₀ i) → (∀ i, (z' i).val = e+z₀ i) →
      |reading Λ ν n (fun k Y => p k (Y-point n e)) q z' - reading Λ ν n p q z| ≤
        ε * Harmonic.norm ν (2^n) (q ∘ Sum.inr) := by
  have hN := Harmonic.norm_pos hν (2^n) (q ∘ Sum.inr)
  filter_upwards [reading_limit (n := n) hν hp (q := q) z₀ (half_pos he),
    reading_limit hν hp' (q := q) (fun i => e+z₀ i) (half_pos he)] with Λ h₁ h₂ z z' hz hz'
  have h₃ := h₁ z hz
  have h₄ := h₂ z' hz'
  rw [smear_shift hν] at h₄
  rw [← div_le_iff₀ hN,← abs_of_pos hN,← abs_div,sub_div]
  rw [abs_sub_comm] at h₃
  exact (abs_sub_le _ (smear ν n p q z₀) _).trans (by linarith only [h₃,h₄])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
end
