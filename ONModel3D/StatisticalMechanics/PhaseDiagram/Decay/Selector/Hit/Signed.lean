module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Interpolate
import Mathlib.Tactic

/-! The magnetic moments, with or without a double label at the root, for
arbitrary real continuous windows supported away from the root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open Filter Function MeasureTheory Set
open Far.Domination (link lookOn continuous_lookOn tendsto_mean tendsto_reading)
open scoped Topology BoundedContinuousFunction

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B : Finset Site} {y : Site}
  {M : SpinConfiguration N → Fin N → ℝ} {G : SpinConfiguration N → Fin N → Fin N → ℝ}
  {δ c : ℝ} {i j : Fin N}

open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Far (square square_nonneg)
open scoped ComplexConjugate

variable {X Y : SpinConfiguration N → ℂ} {a b : ℝ}

open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Tensor (corner point)

variable {l u : Fin 3 → ℝ} {ψ f : Space → ℝ} {L R : ℕ}

open Chain (sample newton)
open Duration (Window)

open Chain (coefficient)
open Metric

variable {w : Window} {p : ℕ}

variable {g : Space → ℝ}

theorem wave_line (R L : ℕ) (f g : Space → ℝ) (t : ℝ) (σ : SpinConfiguration N) :
    wave i j ν R L (fun x => f x + t * g x) σ = wave i j ν R L f σ + t * wave i j ν R L g σ := by
  have hs : sample R L (fun x => f x + t * g x) = sample R L f + t • sample R L g := by
    ext x
    simp only [Chain.sample_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [wave, wave, wave, hs, Duration.window_add, Duration.window_smul, add_div, mul_div_assoc]

theorem raw_line (R L p : ℕ) (f g : Space → ℝ) :
    Interpolates p (fun t => raw ν (wave i j ν R L (fun x => f x + t * g x)) p) := by
  unfold raw
  apply Interpolates.integral
  · intro σ
    simpa only [wave_line, one_mul] using Interpolates.quad p (Quad.const 1)
      (Quad.norm (wave i j ν R L f σ) (wave i j ν R L g σ))
  · exact fun _ => compact_integrable ((continuous_wave.norm.pow 2).pow p)

theorem marked_line (R L p : ℕ) (f g : Space → ℝ) :
    Interpolates p (fun t => marked ν (wave i j ν R L (fun x => f x + t * g x)) (label i j ν R) p /
      coefficient i j ν R) := by
  have hI : Interpolates p fun t =>
      marked ν (wave i j ν R L (fun x => f x + t * g x)) (label i j ν R) p := by
    unfold marked
    apply Interpolates.integral
    · intro σ
      simpa only [wave_line] using Interpolates.quad p
        (Quad.tensor (label i j ν R σ) (wave i j ν R L f σ) (wave i j ν R L g σ))
        (Quad.norm (wave i j ν R L f σ) (wave i j ν R L g σ))
    · intro t
      have hw := continuous_wave (i := i) (j := j) (ν := ν) (R := R) (L := L)
        (f := fun x => f x + t * g x)
      exact compact_integrable ((Complex.continuous_re.comp (continuous_label.mul
        (Complex.continuous_conj.comp (hw.pow 2)))).mul ((hw.norm.pow 2).pow p))
  simp only [div_eq_inv_mul]
  exact hI.mul _

theorem quad_pair (hf : Continuous f) (hc : HasCompactSupport f) (hg : Continuous g)
    (hd : HasCompactSupport g) :
    Quad (fun t => pair (fun x => f x + t * g x) (fun x => f x + t * g x)) :=
  ⟨pair f f, 2 * pair f g, pair g g, fun t => by
    dsimp only
    rw [pair_line hf hc hg hd]
    ring⟩

theorem quad_newton (hf : Continuous f) (hc : HasCompactSupport f) (hg : Continuous g)
    (hd : HasCompactSupport g) :
    Quad (fun t => newton (fun x => f x + t * g x) 0 ^ 2) :=
  ⟨newton f 0 ^ 2, 2 * newton f 0 * newton g 0, newton g 0 ^ 2, fun t => by
    dsimp only
    rw [newton_line hf hc hg hd]
    ring⟩

theorem signed_split (hf : Continuous f) (hs : tsupport f ⊆ ball 0 L) :
    ∃ g h : Space → ℝ, f = (fun x => g x + (-1:ℝ) * h x) ∧ Continuous g ∧ HasCompactSupport g ∧
      Continuous h ∧ HasCompactSupport h ∧ ∀ t : ℝ, 0 ≤ t →
        (0 ≤ fun x => g x + t * h x) ∧ tsupport (fun x => g x + t * h x) ⊆ tsupport f := by
  let g := fun x => |f x|
  let h := fun x => |f x| - f x
  have he : f = fun x => g x + (-1 : ℝ) * h x := by funext x; dsimp only [g, h]; ring
  have hg : tsupport g ⊆ tsupport f := closure_mono fun x hx h0 => hx (by simp [g, h0])
  have hh : tsupport h ⊆ tsupport f := closure_mono fun x hx h0 => hx (by simp [h, h0])
  refine ⟨g, h, he, hf.abs, compact_of_inside (hg.trans hs), hf.abs.sub hf,
    compact_of_inside (hh.trans hs), fun t ht => ⟨fun x => ?_, ?_⟩⟩
  · exact add_nonneg (abs_nonneg _) (mul_nonneg ht (sub_nonneg.mpr (le_abs_self _)))
  · exact (tsupport_add _ _).trans (union_subset hg (tsupport_mul_subset_right.trans hh))

section Limit

variable (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
  (hq : Combine.Quadratic ν) (hr : Chain.IsFree i j ν) (hf : Continuous f)
  (hL : 1 ≤ L) (hs : tsupport f ⊆ ball 0 L)
include hN h hij hq hr hf hL hs

/-- The ordinary squared norm has the moments of an exponential variable. -/
theorem raw_limit (p : ℕ) :
    Tendsto (fun R => raw ν (wave i j ν R L f) p) atTop (𝓝 ((p.factorial : ℝ) * pair f f ^ p)) := by
  obtain ⟨g, k, he, hg, hc, hk, hd, ht⟩ := signed_split hf hs
  rw [he]
  refine Interpolates.limit (f := fun R t => raw ν (wave i j ν R L (fun x => g x + t * k x)) p)
    (F := fun t => (p.factorial : ℝ) * pair (fun x => g x + t * k x) (fun x => g x + t * k x) ^ p)
    (fun R => raw_line _ _ _ _ _) (Interpolates.quad p (Quad.const _) (quad_pair hg hc hk hd)) ?_
  exact fun t h0 => raw_nonneg_limit hN h hij hq hr (hg.add (continuous_const.mul hk)) hL
    ((ht t h0).2.trans hs) (ht t h0).1 _

/-- For every polynomial in the magnetic squared norm the response of the double
label is that of the projected Gaussian square. -/
theorem marked_limit (ho : (0 : Space) ∉ tsupport f) (p : ℕ) :
    Tendsto (fun R => marked ν (wave i j ν R L f) (label i j ν R) p / coefficient i j ν R)
      atTop (𝓝 (((p + 2).factorial : ℝ) * (pair f f ^ p * newton f 0 ^ 2))) := by
  obtain ⟨g, k, he, hg, hc, hk, hd, ht⟩ := signed_split hf hs
  rw [he, mul_comm (_ ^ p)]
  refine Interpolates.limit (f := fun R t => marked ν
      (wave i j ν R L (fun x => g x + t * k x)) (label i j ν R) p / coefficient i j ν R)
    (F := fun t => ((p + 2).factorial : ℝ) * (newton (fun x => g x + t * k x) 0 ^ 2 *
      pair (fun x => g x + t * k x) (fun x => g x + t * k x) ^ p))
    (fun R => marked_line _ _ _ _ _)
    ((Interpolates.quad p (quad_newton hg hc hk hd) (quad_pair hg hc hk hd)).mul _) ?_
  intro t h0
  rw [mul_comm (_ ^ 2) (_ ^ p)]
  exact marked_nonneg_limit hN h hij hq hr (hg.add (continuous_const.mul hk)) hL
    ((ht t h0).2.trans hs) (ht t h0).1 (fun hx => ho ((ht t h0).2 hx)) _

end Limit

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
