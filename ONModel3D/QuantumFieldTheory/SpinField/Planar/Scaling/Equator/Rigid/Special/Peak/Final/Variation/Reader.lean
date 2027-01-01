module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Optical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A source test is linear on compact signals and has a common analytic
estimate along the chosen background segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile (codim)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource Pricing)
open QFTInfra.Foundation (Point)
open Source.Expansion (affine Series raw Segment)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {A B C R H K r M : ℝ}
    {F : Frame} {f g u ω b : Point 2 → ℝ} {P : Pricing F.ν B}
    {J : (Point 2 → ℝ) → ℝ → ℝ}

structure Reader (R K : ℝ) (J : (Point 2 → ℝ) → ℝ → ℝ) : Prop where
  nonneg : 0 ≤ K
  sub : ∀ {u v}, CompactSource u → CompactSource v → ∀ t, J (u-v) t = J u t - J v t
  scale : ∀ u (a t : ℝ), J (a • u) t = a * J u t
  series : ∀ {H u}, Signal R H u → Series (K*H) (J u)

theorem compact_mul (h : CompactSource u) (hf : Continuous f) : CompactSource (f*u) := by
  obtain ⟨m,hm⟩ := h.compact.isCompact.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨?_,h.compact.mul_left⟩
  refine (h.integrable.norm.const_mul m).mono' (hf.aestronglyMeasurable.mul
    h.integrable.aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [Pi.mul_apply,norm_mul]
  by_cases hx : u x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_right (hm x (subset_closure hx)) (norm_nonneg _)

theorem compact_scale (h : CompactSource u) (a : ℝ) : CompactSource (a • u) :=
  ⟨h.integrable.smul _,h.compact.smul_left (f := fun _ => a)⟩

theorem Reader.add (h : Reader R K J) (hu : CompactSource u) (hf : CompactSource f) (t : ℝ) :
    J (u+f) t = J u t + J f t := by
  rw [← sub_neg_eq_add,← neg_one_smul ℝ f,h.sub hu (compact_scale hf _),h.scale]
  ring

theorem Reader.poly (h : Reader R K J) {c : ℕ → Point 2 → ℝ}
    (hc : ∀ k, CompactSource (c k)) (n : ℕ) (t : ℝ) :
    CompactSource (∑ k ∈ Finset.range n, (t^k) • c k) ∧
    J (∑ k ∈ Finset.range n, (t^k) • c k) t = ∑ k ∈ Finset.range n, t^k * J (c k) t := by
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    have he := h.scale (c 0) 0 t
    rw [zero_smul,zero_mul] at he
    exact ⟨⟨integrable_zero _ _ _,HasCompactSupport.zero⟩,he⟩
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    have hv := compact_scale (hc n) (t^n)
    exact ⟨⟨ih.1.integrable.add hv.integrable,ih.1.compact.add hv.compact⟩,
      by rw [h.add ih.1 hv,ih.2,h.scale]⟩

theorem Reader.expand (h : Reader R K J) {c : ℕ → Point 2 → ℝ} {w : ℝ → Point 2 → ℝ}
    (hH : 0 ≤ H) (hc : ∀ k, CompactSource (c k))
    (hc' : ∀ k < n, Signal R H (c k)) (hw : ∀ t, CompactSource (w t))
    (hs : ∀ t x, ‖x‖ > R → w t x = 0)
    (he : ∀ t x, |w t x - ∑ k ∈ Finset.range n, t^k * c k x| ≤ H*|t|^n) :
    Jet n (((n:ℝ)+2)*(K*H)) (fun t => J (w t) t) := by
  have hh := h.nonneg
  have hp : ∀ m ≤ n, Series ((m:ℝ)*(K*H))
      (fun t => ∑ k ∈ Finset.range m, t^k * J (c k) t) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Finset.range_zero,Finset.sum_empty,Nat.cast_zero,zero_mul]
      exact ⟨fun _ => 0,by simp,fun _ _ => by simp⟩
    | succ m ih =>
      intro hm
      have hu (j : ℕ) : Series (K*H) (fun t => t^j * J (c m) t) := by
        induction j with
        | zero => simpa only [pow_zero,one_mul] using h.series (hc' m hm)
        | succ j hj => exact hj.times.congr fun _ _ => by rw [pow_succ]; ring
      simp only [Finset.sum_range_succ,Nat.cast_succ,add_mul,one_mul]
      exact (ih (by omega)).add (hu m)
  refine ⟨_,(hp n le_rfl).mono (by gcongr; linarith),fun t ht => ?_⟩
  obtain ⟨hc₀,hc₁⟩ := h.poly hc n t
  rw [← hc₁,← h.sub (hw t) hc₀]
  have hm : Signal R (H*|t|^n) (w t - ∑ k ∈ Finset.range n, (t^k) • c k) := by
    refine ⟨(hw t).sub hc₀,fun x hx => ?_,fun x => ?_⟩
    · rw [Pi.sub_apply,hs t x hx,Finset.sum_apply,Finset.sum_eq_zero,sub_zero]
      intro k hk
      rw [Pi.smul_apply,(hc' k (Finset.mem_range.mp hk)).support x hx,smul_zero]
    simpa only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using he t x
  refine (series_bound (h.series hm) ht).trans ?_
  rw [add_mul,add_mul]
  linarith only [show 0 ≤ (n:ℝ) * (K*H) * |t|^n by positivity]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
