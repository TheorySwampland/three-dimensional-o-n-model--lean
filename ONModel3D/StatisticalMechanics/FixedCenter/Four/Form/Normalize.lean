module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Form.First
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Oblique.Definition

/-! The scalar mass is the observation density. The first variation in the
oblique test is the record divergence multiplied by this same density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Form

open MeasureTheory Moderate Elliptic
open scoped ContDiff

variable {N : ℕ+} {T : Type} [Fintype T] [AddCommGroup T] [DecidableEq T]
  {a b : Fin N} (β : ℝ) (p : Site →+ T) (hab : a ≠ b) (s h : ℝ) (c : Fin N)
  (S : Finset T) (w : T → ℝ) {ψ : (S → ℝ) → ℝ}

omit [DecidableEq T] in
theorem density_pos (a b : Fin N) (ξ : S → ℝ) :
    let ν := Record.law (pendantAction β p a b s h)
    0 < Noise.density S ν (Weak.axis Sum.inr c) ξ := by
  intro ν
  have : IsProbabilityMeasure ν := Record.law_probability
    (Anisotropy.continuous_pendantAction β p a b s h)
  have hc : Continuous (fun σ : Vertex T → Spin N => Noise.phi S (Weak.axis Sum.inr c σ) ξ) :=
    (Weak.probe_phi S (Weak.continuous_axis Sum.inr c)).cont ξ
  refine (integral_pos_iff_support_of_nonneg
    (fun _ => Noise.phi_nonneg _ _ _) (Record.integrable_continuous (μ := ν) hc)).mpr ?_
  have he : Function.support (fun σ : Vertex T → Spin N => Noise.phi S (Weak.axis Sum.inr c σ) ξ) =
      Set.univ := Set.eq_univ_of_forall fun _ => (Noise.phi_pos _ _ _).ne'
  rw [he, measure_univ]
  exact one_pos

include hab in
theorem mass_density (ξ : S → ℝ) :
    Wick.mass (Pivot.J β p) (Pivot.u a h) (Pivot.f β p a b s h c S ξ) 1 =
      Noise.density S (Record.law (pendantAction β p a b s h)) (Weak.axis Sum.inr c) ξ := by
  have he := Pivot.mass_f β p hab s h c S ξ fun _ => 1
  simp only [mul_one] at he
  exact he

omit [AddCommGroup T] in
theorem oblique_trial (b : Fin N) (ψ : (S → ℝ) → ℝ) (ξ : S → ℝ)
    (σ : Vertex T → Spin N) :
    let v (i : S) := D i ψ ξ
    let d (i : S) := D i (D i ψ) ξ
    let y (i : Vertex T) := (σ i).val
    Noise.phi S (fun k : T => y (.inr k) c) ξ *
      (Oblique.D Sum.inr b c S ξ d v y * Wick.readout b (Pivot.lift w) y) =
      ∑ i, trial S Sum.inr b c w ψ ξ i σ := by
  intro v d y
  have hw : Wick.readout b (Pivot.lift w) y = Weak.weighted Sum.inr b w σ :=
    Pivot.sum_lift w (fun i => y i b)
  rw [hw, Oblique.D, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [trial, v, d, y, Weak.amplitude, Weak.axis]
  rw [show Weak.axis Sum.inr c σ = (fun k : T => (σ (.inr k)).val c) from rfl]
  ring

include hab in
theorem first_divergence (hψ : ContDiff ℝ ∞ ψ) (ξ : S → ℝ) :
    let ν := Record.law (pendantAction β p a b s h)
    let A := Weak.A S ν Sum.inr b c w
    let v (i : S) := D i ψ ξ
    let d (i : S) := D i (D i ψ) ξ
    Wick.first (Pivot.J β p) (Pivot.u a h) b (Pivot.lift w)
      (fun y => Pivot.f β p a b s h c S ξ y * Oblique.D Sum.inr b c S ξ d v y) =
        -divergence A ψ ξ := by
  intro ν A v d
  have : IsProbabilityMeasure ν := Record.law_probability
    (Anisotropy.continuous_pendantAction β p a b s h)
  rw [Wick.first]
  simp only [mul_assoc (Pivot.f _ _ _ _ _ _ _ _ _ _)]
  rw [Pivot.mass_f β p hab s h c S ξ (fun y =>
    Oblique.D Sum.inr b c S ξ d v y * Wick.readout b (Pivot.lift w) y)]
  refine Eq.trans ?_ (integral_trials S ν Sum.inr b c w hψ ξ)
  exact integral_congr_ae (ae_of_all _ fun σ => oblique_trial c S w b ψ ξ σ)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Form
end
