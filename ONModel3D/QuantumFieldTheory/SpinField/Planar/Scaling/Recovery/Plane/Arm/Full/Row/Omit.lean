module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Full.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Forecast
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Full.Row.Reading
import Mathlib.Tactic.Ring

/-! If the diagonal does not read a region, its row limit is approximated
by digit readings outside the region. Every other reading may be replaced
in the test by its conditional mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Full

open Critical Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light (Index Patch)
open Scaling.Equator.Loop.Time.Light.Wave (rest)
open Scaling.Equator.Plane (data sample)
open Scaling.Equator.Plane.Bridge (Config)
open Recovery.Plane.Contact (planePosition)
open Collar (predicted expected waves)
open Hole (Reading)
open NonGaussian (betaChi)
open scoped Topology

private theorem test_forecast {α : Type} [DecidableEq α] {D A : Finset α}
    (μ : ProbabilityMeasure (α → Bool)) (hA : A ⊆ D) (f : UniqueCFT.Entropy.Pattern D → ℝ)
    (g : UniqueCFT.Entropy.Pattern (D \ A) → ℝ) :
    (∑ w, UniqueCFT.Entropy.weight μ w * (f w * g (rest A w))) =
      ∑ w : UniqueCFT.Entropy.Pattern D, UniqueCFT.Entropy.weight μ w *
        (Hole.Forecast.forecast μ hA f (rest A w) * g (rest A w)) := by
  have h₁ := Predict.variance μ hA f g
  have h₂ := Predict.variance μ hA f (fun x => -g x)
  have hs (F : UniqueCFT.Entropy.Pattern D → ℝ) :
      (∑ w, UniqueCFT.Entropy.weight μ w * (F w - -g (rest A w))^2) =
        (∑ w, UniqueCFT.Entropy.weight μ w * (F w - g (rest A w))^2) +
          4 * ∑ w, UniqueCFT.Entropy.weight μ w * (F w * g (rest A w)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  have hf := hs f
  have hF := hs fun w => Hole.Forecast.forecast μ hA f (rest A w)
  linarith only [h₁, h₂, hf, hF]

private theorem finite_error {α : Type} [DecidableEq α] {D A : Finset α}
    (μ : ProbabilityMeasure (α → Bool)) (hA : A ⊆ D) (b c f : UniqueCFT.Entropy.Pattern D → ℝ)
    (hf : ∀ w, |f w| ≤ 1) (hq : ∀ x y, rest A x = rest A y → f x = f y) :
    ((∑ w, UniqueCFT.Entropy.weight μ w * (b w * f w)) -
        ∑ w, UniqueCFT.Entropy.weight μ w * (c w * f w))^2 ≤
      ∑ w : UniqueCFT.Entropy.Pattern D, UniqueCFT.Entropy.weight μ w *
        (Hole.Forecast.forecast μ hA b (rest A w) - c w)^2 := by
  classical
  let g (x : UniqueCFT.Entropy.Pattern (D \ A)) : ℝ := if h : ∃ w, rest A w = x then f h.choose else 0
  have hg (w : UniqueCFT.Entropy.Pattern D) : f w = g (rest A w) := by
    have h : ∃ v, rest A v = rest A w := ⟨w, rfl⟩
    change _ = dite _ _ _
    rw [dite_eq_left h]
    exact (hq _ _ h.choose_spec).symm
  have hb := test_forecast μ hA b g
  simp only [← hg] at hb
  have hm (w : UniqueCFT.Entropy.Pattern D) : 0 ≤ UniqueCFT.Entropy.weight μ w := weight_nonneg _ _
  rw [hb, ← Finset.sum_sub_distrib]
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun w => UniqueCFT.Entropy.weight μ w * (Hole.Forecast.forecast μ hA b (rest A w) * f w) -
      UniqueCFT.Entropy.weight μ w * (c w * f w))
    (f := fun w => UniqueCFT.Entropy.weight μ w * (Hole.Forecast.forecast μ hA b (rest A w) - c w)^2)
    (g := fun w => UniqueCFT.Entropy.weight μ w * f w^2)
    (fun w _ => mul_nonneg (hm w) (sq_nonneg _)) (fun w _ => mul_nonneg (hm w) (sq_nonneg _))
    (fun w _ => le_of_eq (by ring))
  refine hcs.trans (mul_le_of_le_one_right
    (Finset.sum_nonneg fun w _ => mul_nonneg (hm w) (sq_nonneg _)) ?_)
  refine (Finset.sum_le_sum fun w _ => mul_le_of_le_one_right (hm w) ?_).trans_eq
    (UniqueCFT.Entropy.sum_weight μ D)
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf w) 2

private theorem close {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {b c g : H} {δ : ℝ}
    (hδ : 0 ≤ δ) (hb : ‖b - g‖ ≤ δ) (hc : ‖c‖ ≤ 1) (hg : ‖g‖ ≤ 1)
    (h₁ : |(inner ℂ b g).re - (inner ℂ c g).re| ≤ δ)
    (h₂ : |(inner ℂ b c).re - (inner ℂ c c).re| ≤ δ) : ‖c - g‖^2 ≤ 4 * δ := by
  have h₃ : |(inner ℂ (b - g) (c - g)).re| ≤ 2 * δ := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    have hn : ‖c - g‖ ≤ 2 := (norm_sub_le _ _).trans ((add_le_add hc hg).trans_eq one_add_one_eq_two)
    exact (mul_le_mul hb hn (norm_nonneg _) hδ).trans_eq (mul_comm _ _)
  have hsq : ‖c - g‖^2 = (inner ℂ (b - g) (c - g)).re -
      ((inner ℂ b c).re - (inner ℂ c c).re) + ((inner ℂ b g).re - (inner ℂ c g).re) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    simp only [inner_sub_left, inner_sub_right, RCLike.re_eq_complex_re, Complex.sub_re]
    ring
  rw [hsq]
  linarith only [abs_le.mp h₁, abs_le.mp h₂, abs_le.mp h₃]

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (a : ℕ → Spacing) {D : Set ℂ} (hD : Bornology.IsBounded D ∨ Bornology.IsBounded Dᶜ) (i : ℕ)
    (f : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1)
    (ho : ∀ᶠ q : ℕ × ℕ in W, ∀ x y : Law.Words (i, q),
      rest (Law.bits a D (i, q)) x = rest (Law.bits a D (i, q)) y → f (i, q) x = f (i, q) y)

include hν hW hD hf ho in
/-- Two readings with the same conditional mean pair alike with a
diagonal that omits the region. -/
theorem omit_error (b c : Reading) (hc : ∀ k ∈ c.s, planePosition (a i) k.1 ∉ D) {s t : ℝ}
    (hs : Tendsto (fun q : ℕ × ℕ => ∑ w : Law.Words (i, q),
      Law.mass (i, q) w * (b.wave (i, q) w * f (i, q) w)) W (𝓝 s))
    (ht : Tendsto (fun q : ℕ × ℕ => ∑ w : Law.Words (i, q),
      Law.mass (i, q) w * (c.wave (i, q) w * f (i, q) w)) W (𝓝 t)) :
    (s - t)^2 ≤ ∫ σ, (c.value σ - expected ν (a i) D b σ)^2 ∂ν.toMeasure := by
  exact le_of_tendsto_of_tendsto ((hs.sub ht).pow 2)
    ((Collar.row_limit hν a hD i b c hc).mono_left hW) (ho.mono fun q hq =>
      finite_error (data (sample q.1)) (Law.bits_le a D (i, q)) (b.wave (i, q)) (c.wave (i, q))
        (f (i, q)) (hf (i, q)) hq)

private theorem limit_norm : ‖limit ν W i f hf‖ ≤ 1 := by
  have h := Light.Edge.rowWeak_norm ν W i (Law.seq f hf) (K := 1)
    (.of_forall fun q => Law.norm_row f hf (i, q))
  exact ((Light.Edge.rowWeak ν W i (Law.seq f hf)).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) h).trans (UniqueCFT.Entropy.Planar.norm_vacuum _ _).le)

include hν hW hD ho in
/-- A digit reading outside the region is arbitrarily close to the row limit. -/
theorem approximate_outside {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Reading, (∀ k ∈ c.s, planePosition (a i) k.1 ∉ D) ∧ ‖c.lattice ν - limit ν W i f hf‖ < ε := by
  let δ := ε^2 / 5
  have hδ : 0 < δ := by positivity
  let g := limit ν W i f hf
  obtain ⟨b, hb⟩ := approximate hν hW i f hf hδ
  obtain ⟨c, hc, hce⟩ := Predict.conditional_reading ν
    (Scaling.Equator.Contact.Outer.Multiply.Magnetic.measurable_value b)
    (fun σ => b.le_one _) (a i) D (sq_pos_of_pos hδ)
  refine ⟨c, hc, ?_⟩
  have hre (d : Reading) : Tendsto (fun q : ℕ × ℕ => ∑ w : Law.Words (i, q),
      Law.mass (i, q) w * (d.wave (i, q) w * f (i, q) w)) W (𝓝 (inner ℂ (d.lattice ν) g).re) :=
    ((Complex.continuous_re.tendsto _).comp (pair i f hf hν hW d)).congr fun q => Complex.ofReal_re _
  have h₁ : |(inner ℂ (b.lattice ν) g).re - (inner ℂ (c.lattice ν) g).re| ≤ δ :=
    abs_le_of_sq_le_sq ((omit_error hν hW a hD i f hf ho b c hc (hre b) (hre c)).trans hce.le) hδ.le
  have h₂ : |(∫ σ, b.value σ * c.value σ ∂ν.toMeasure) - ∫ σ, c.value σ * c.value σ ∂ν.toMeasure| ≤ δ := by
    refine abs_le_of_sq_le_sq ((omit_error hν hW a hD i (waves c) (fun p => c.abs_wave_le_one p)
      (.of_forall fun q x y hxy => ?_) b c hc
      ((Predict.table_mul_limit hν i b c).mono_left hW)
      ((Predict.table_mul_limit hν i c c).mono_left hW)).trans hce.le) hδ.le
    obtain ⟨u, _, hu⟩ := Collar.wave_outside a D c (i, q) hc
    change c.wave (i, q) x = c.wave (i, q) y
    rw [hu, hu, hxy]
  have h₂' : |(inner ℂ (b.lattice ν) (c.lattice ν)).re - (inner ℂ (c.lattice ν) (c.lattice ν)).re| ≤ δ := by
    rwa [inner_lattice, inner_lattice, Complex.ofReal_re, Complex.ofReal_re]
  refine (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ((close hδ.le hb.le (c.norm_lattice_le_one ν)
    (limit_norm i f hf) h₁ h₂').trans_lt ?_)
  have he : 5 * δ = ε^2 := mul_div_cancel₀ _ (by norm_num)
  linarith only [he, hδ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Full
end
