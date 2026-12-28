module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Recovery
import Mathlib.Tactic.NormNum

/-! The tilted experiment realizes the source of a stationary table.
The bound on the ratio concerns the finite polynomial partition, not
the unknown exponential moment of the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tilt

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology

variable {Ω : ℕ → Type*} [∀ m, TopologicalSpace (Ω m)] [∀ m, MeasurableSpace (Ω m)]
    {T : ∀ n, Tilt (Ω n)} {p : Seminorm ℝ (SpinTest 2)} {G : Source} {d : ℕ → ℝ}

/-- The sum of squares uses the responses after division by the
zero-source weights. Uniformity is over the entire seminorm ball. -/
def Small (T : ∀ n, Tilt (Ω n)) (p : Seminorm ℝ (SpinTest 2)) (d : ℕ → ℝ) : Prop :=
  Tendsto d atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ f, p f ≤ 1 → ∀ x,
    (∑ i, (T n).increment x f i ^ 2) ≤ d n

/-- Sufficient microscopic bounds on the unnormalized responses. -/
theorem small_of_cells {u : ℕ → ℝ}
    (hw : ∀ᶠ n in atTop, ∀ i x, 1/2 ≤ (T n).weight i x)
    (hu : ∀ᶠ n in atTop, ∀ f, p f ≤ 1 → ∀ i x, |(T n).response i x f| ≤ u n)
    (ht : Tendsto (fun n => ((T n).size : ℝ) * u n ^ 2) atTop (𝓝 0)) :
    Small T p (fun n => ((T n).size : ℝ) * (2 * u n) ^ 2) := by
  refine ⟨?_, ?_⟩
  · simpa only [mul_pow, mul_left_comm, mul_zero] using ht.const_mul (2^2)
  filter_upwards [hw, hu] with n hw' hu'
  intro f hf x
  have h (i : Fin (T n).size) : |(T n).increment x f i| ≤ 2 * u n := by
    rw [increment, abs_mul, abs_inv, abs_of_pos ((T n).positive i x)]
    have hm : ((T n).weight i x)⁻¹ ≤ 2 := by
      simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/2) (hw' i x)
    exact mul_le_mul hm (hu' f hf i x) (abs_nonneg _) (by norm_num)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq_abs]
    using Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      pow_le_pow_left₀ (abs_nonneg _) (h i) 2)

/-- Commutation of the scalar source and the test window. -/
def RatioLimit (T : ∀ n, Tilt (Ω n)) (G : Source) : Prop :=
  ∀ f : SpinTest 2, ∀ᶠ t : ℝ in 𝓝 0,
    Tendsto (fun n => (T n).ratio (t • f)) atTop (𝓝 (G f t))

variable [∀ m, CompactSpace (Ω m)] [∀ m, OpensMeasurableSpace (Ω m)]

theorem Small.approaches (h : Small T p d) (hl : RatioLimit T G) :
    Approaches (fun n => (T n).law) G := by
  intro f
  have hs : ∀ᶠ t : ℝ in 𝓝 0, p (t • f) ≤ 1 := by
    have hc : Tendsto (fun t : ℝ => ‖t‖ * p f) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ => ‖t‖ * p f) by fun_prop).tendsto 0
    simpa only [map_smul_eq_mul] using hc.eventually_le_const zero_lt_one
  filter_upwards [hl f, hs] with t ht hf
  have hu : Tendsto (fun n => exp (2*d n) * (T n).ratio (t • f)) atTop (𝓝 (G f t)) := by
    simpa using ((h.1.const_mul 2).rexp.mul ht)
  have he : ∀ᶠ n in atTop, (T n).ratio (t • f) ≤
        mgf (fun ω : Field 2 => ω f) (T n).law.toMeasure t ∧
      mgf (fun ω : Field 2 => ω f) (T n).law.toMeasure t ≤
        exp (2*d n) * (T n).ratio (t • f) := by
    filter_upwards [h.1.eventually_le_const (by norm_num : (0:ℝ) < 1/4), h.2] with n hd' hs'
    simpa only [mgf, map_smul, smul_eq_mul] using (T n).compare hd' (hs' _ hf)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht hu
    (he.mono fun _ hn => hn.1) (he.mono fun _ hn => hn.2)

theorem Small.bounded (h : Small T p d) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ᶠ n in atTop, ∀ f, p f ≤ 1 → (T n).ratio f ≤ B) :
    ∀ᶠ n in atTop, Bounded p (exp (1/2) * B) (T n).law := by
  filter_upwards [h.1.eventually_le_const (by norm_num : (0:ℝ) < 1/4), h.2, hb]
    with n hd hs hu
  intro f hf
  refine ⟨(T n).integrable_exp f, ((T n).compare hd (hs _ hf)).2.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (hu f hf) (exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) hB)

/-- The finite-depth polynomial comparison and the squared-response
bound provide the approximation required by the simultaneous selection. -/
theorem Small.trials (h : Small T p d) (hp : Continuous p) (hl : RatioLimit T G)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ᶠ n in atTop, ∀ f, p f ≤ 1 → (T n).ratio f ≤ B) :
    Trials G := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.bounded hB hb)
  exact ⟨fun n => (T (n+N)).law, p, _, hp, fun n => hN _ (Nat.le_add_left N n),
    (h.approaches hl).comp (tendsto_add_atTop_nat N)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tilt
