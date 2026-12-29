module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law.Operator.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Mix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Forecast.Row
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law.Marginal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Finite.Forecast
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Predict.Variance
import Mathlib.Tactic.Ring

/-! Diagonals that omit one hole and agree on the true vacuum also agree on
the root of the conditional product law. Forecasts keep this agreement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset

open Critical (Spacing)
open Filter MeasureTheory
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Loop.Time.Light.Wave (rest)
open Scaling.Equator.Contact.Outer.Multiply
open Hole (Reading)
open UniqueCFT.Entropy (weight_nonneg)
open Collar (predicted)
open scoped Topology

variable (V : Ultrafilter Index)

theorem op_reading (b : ℕ → Reading) :
    Law.op V (fun p => (b p.1).wave p) (fun p => (b p.1).abs_wave_le_one p) = Magnetic.op V b := rfl

/-- Two diagonals agree on a vector of real square roots when their weighted
mean-square distance vanishes. -/
theorem op_eq_iff (x : Ultra.sections Wave.Layer) (m : ∀ p, Law.Words p → ℝ) (hm : ∀ p w, 0 ≤ m p w)
    (hx : ∀ p w, (x.val p).ofLp w = ((√(m p w) : ℝ) : ℂ)) (f g : Law.FunctionSpace)
    (hf : ∀ p w, |f p w| ≤ 1) (hg : ∀ p w, |g p w| ≤ 1) :
    Law.op V f hf (Ultra.vector V x) = Law.op V g hg (Ultra.vector V x) ↔
      Tendsto (fun p => ∑ w, m p w * (f p w - g p w)^2) V (𝓝 0) := by
  have hn (p : Index) : ‖(Ultra.act (Law.seq f hf) x - Ultra.act (Law.seq g hg) x).val p‖^2 =
      ∑ w, m p w * (f p w - g p w)^2 := by
    change ‖Law.row f p (x.val p) - Law.row g p (x.val p)‖^2 = _
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [WithLp.ofLp_sub, Pi.sub_apply, Law.row_apply, Law.row_apply]
    change ‖(f p w : ℂ) * (x.val p).ofLp w - (g p w : ℂ) * (x.val p).ofLp w‖^2 = _
    rw [hx, ← sub_mul, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, mul_pow, Real.sq_sqrt (hm p w), mul_comm]
  have hv := Ultra.norm_vector V (Ultra.act (Law.seq f hf) x - Ultra.act (Law.seq g hg) x)
  rw [Law.op, Law.op, Ultra.operator_vector, Ultra.operator_vector, ← sub_eq_zero, ← map_sub]
  constructor
  · intro h
    rw [h, norm_zero] at hv
    have h₂ := hv.pow 2
    rw [zero_pow two_ne_zero] at h₂
    exact h₂.congr hn
  · intro h
    have h₂ := tendsto_nhds_unique (hv.pow 2) (h.congr fun p => (hn p).symm)
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h₂)

theorem state_eq_iff (f g : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1) (hg : ∀ p w, |g p w| ≤ 1) :
    Law.op V f hf (Ultra.vector V Wave.state) = Law.op V g hg (Ultra.vector V Wave.state) ↔
      Tendsto (fun p => ∑ w, Law.mass p w * (f p w - g p w)^2) V (𝓝 0) :=
  op_eq_iff V Wave.state (fun p => Law.mass p) (fun _ _ => weight_nonneg _ _) (fun _ _ => rfl) f g hf hg

variable (a : ℕ → Spacing) {X Y : Set ℂ} (hd : Disjoint X Y)

theorem root_eq_iff (f g : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1) (hg : ∀ p w, |g p w| ≤ 1) :
    Law.op V f hf (Ultra.vector V (Law.root a X Y hd)) =
        Law.op V g hg (Ultra.vector V (Law.root a X Y hd)) ↔
      Tendsto (fun p => ∑ w, Law.reference a X Y p w * (f p w - g p w)^2) V (𝓝 0) :=
  op_eq_iff V (Law.root a X Y hd) (Law.reference a X Y) (Law.reference_nonneg a X Y)
    (fun _ _ => rfl) f g hf hg

private theorem factor_rest {α : Type} [DecidableEq α] {D A : Finset α}
    {g : UniqueCFT.Entropy.Pattern D → ℝ} (hg : ∀ x y, rest A x = rest A y → g x = g y) :
    ∃ k : UniqueCFT.Entropy.Pattern (D \ A) → ℝ, g = k ∘ rest A := by
  classical
  refine ⟨fun x => if h : ∃ w, rest A w = x then g h.choose else 0, funext fun w => ?_⟩
  have h : ∃ v, rest A v = rest A w := ⟨w, rfl⟩
  change _ = dite _ _ _
  rw [dite_eq_left h]
  exact (hg _ _ h.choose_spec).symm

include hd in
theorem reference_sum (p : Index) (g : Law.Words p → ℝ)
    (hg : ∀ x y, rest (Law.bits a Y p) x = rest (Law.bits a Y p) y → g x = g y) :
    (∑ w, Law.reference a X Y p w * g w) = ∑ w, Law.mass p w * g w := by
  obtain ⟨k, rfl⟩ := factor_rest hg
  rw [Law.reference_symm]
  exact Law.reference_marginal a Y X p hd.symm k

/-- Agreement on the vacuum passes to the conditional root. -/
theorem root_of_state (f g : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1) (hg : ∀ p w, |g p w| ≤ 1)
    (hof : Law.Outside V a Y f) (hog : Law.Outside V a Y g)
    (h : Law.op V f hf (Ultra.vector V Wave.state) = Law.op V g hg (Ultra.vector V Wave.state)) :
    Law.op V f hf (Ultra.vector V (Law.root a X Y hd)) =
      Law.op V g hg (Ultra.vector V (Law.root a X Y hd)) := by
  refine (root_eq_iff V a hd f g hf hg).mpr (((state_eq_iff V f g hf hg).mp h).congr' ?_)
  filter_upwards [hof, hog] with p h₁ h₂
  exact (reference_sum a hd p _ fun x y hxy => by rw [h₁ x y hxy, h₂ x y hxy]).symm

variable {V a}

theorem predicted_bound (D : Set ℂ) {f : Law.FunctionSpace} (hf : ∀ p w, |f p w| ≤ 1) (p : Index)
    (w : Law.Words p) : |predicted a D f p w| ≤ 1 :=
  Hole.Forecast.forecast_le _ (Law.bits_le a D p) (hf p) _

theorem predicted_outside (V : Ultrafilter Index) (a : ℕ → Spacing) {D E : Set ℂ} (hE : E ⊆ D)
    (f : Law.FunctionSpace) : Law.Outside V a E (predicted a D f) :=
  .of_forall fun p x y h => predicted_rest a f p (rest_mono p (fun k hk => by
    rw [Law.mem_bits] at hk ⊢
    exact ⟨hk.1, hE hk.2⟩) h)

private theorem forecast_sub {α : Type} [DecidableEq α] {D A : Finset α} (μ : ProbabilityMeasure (α → Bool))
    (hA : A ⊆ D) (f g : UniqueCFT.Entropy.Pattern D → ℝ) (x : UniqueCFT.Entropy.Pattern (D \ A)) :
    Hole.Forecast.forecast μ hA (fun w => f w - g w) x =
      Hole.Forecast.forecast μ hA f x - Hole.Forecast.forecast μ hA g x := by
  simp only [Hole.Forecast.forecast, Hole.Variance.mean, Hole.Forecast.table, mul_sub,
    Finset.sum_sub_distrib, sub_div]

private theorem forecast_contract {α : Type} [DecidableEq α] {D A : Finset α} (μ : ProbabilityMeasure (α → Bool))
    (hA : A ⊆ D) (f g : UniqueCFT.Entropy.Pattern D → ℝ) :
    (∑ w, UniqueCFT.Entropy.weight μ w * (Hole.Forecast.forecast μ hA f (rest A w) -
      Hole.Forecast.forecast μ hA g (rest A w))^2) ≤
      ∑ w : UniqueCFT.Entropy.Pattern D, UniqueCFT.Entropy.weight μ w * (f w - g w)^2 := by
  have h := Predict.variance μ hA (fun w => f w - g w) fun _ => 0
  simp only [forecast_sub, sub_zero] at h
  rw [h]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun w _ => mul_nonneg (weight_nonneg μ w) (sq_nonneg _))

/-- Forecasts of diagonals that agree on the vacuum agree there as well. -/
theorem predicted_state (D : Set ℂ) (f g : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1)
    (hg : ∀ p w, |g p w| ≤ 1)
    (h : Law.op V f hf (Ultra.vector V Wave.state) = Law.op V g hg (Ultra.vector V Wave.state)) :
    Law.op V (predicted a D f) (predicted_bound D hf) (Ultra.vector V Wave.state) =
      Law.op V (predicted a D g) (predicted_bound D hg) (Ultra.vector V Wave.state) := by
  refine (state_eq_iff V _ _ _ _).mpr (squeeze_zero (fun p => Finset.sum_nonneg fun w _ =>
    mul_nonneg (weight_nonneg _ _) (sq_nonneg _)) (fun p => ?_) ((state_eq_iff V f g hf hg).mp h))
  exact forecast_contract (Scaling.Equator.Plane.data (Scaling.Equator.Plane.sample p.2.1))
    (Law.bits_le a D p) (f p) (g p)

theorem reading_outside {U : Ultrafilter ℕ} (hv : (V : Filter Index) ≤ mesh U) {D : Set ℂ} {b : ℕ → Reading}
    (hb : ∀ᶠ i in U, ∀ k ∈ (b i).s, Contact.planePosition (a i) k.1 ∉ D) :
    Law.Outside V a D (fun p => (b p.1).wave p) := by
  have hs : ∀ᶠ p in mesh U, ∀ k ∈ (b p.1).s, Contact.planePosition (a p.1) k.1 ∉ D :=
    eventually_mesh.mpr (hb.mono fun _ hi => .of_forall fun _ => .of_forall fun _ => hi)
  filter_upwards [hv hs] with p hp x y hxy
  obtain ⟨g, _, hg⟩ := Collar.wave_outside a D (b p.1) p hp
  rw [hg, hg, hxy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset
end
