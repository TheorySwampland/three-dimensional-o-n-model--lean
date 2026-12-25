module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Slot
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Equation

/-! The noise of the observed tables when the signal is a multiple of the reading of the
observed site plus a drift: positive/companion.md (4) and the first line of positive/single.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder

open MeasureTheory Finset Table.Partition Table.Partition.Series
open Report (Record Known sign Same)

variable {Ω J : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} {T : Walk μ K}
  [DecidableEq J]

namespace Walk

omit [MeasurableSpace Ω] [DecidableEq J] in
theorem moments_base (E : (Ω → ℝ) → ℝ) (F : Ω → ℝ) (f : Option J → Ω → ℝ) :
    base (moments E F f) = moments E F fun i => f (some i) := by
  ext B
  simp only [base_apply, moments, prod_map, Function.Embedding.some_apply]

omit [MeasurableSpace Ω] in
theorem moments_lift (E : (Ω → ℝ) → ℝ) (F : Ω → ℝ) (f : Option J → Ω → ℝ) :
    lift (moments E F f) = moments E (fun ω => F ω * f none ω) fun i => f (some i) := by
  ext B
  simp only [lift_apply, moments, prod_insert (none_notMem B), prod_map,
    Function.Embedding.some_apply, mul_assoc]

theorem ratio_linear {w F G : Ω → ℝ} (hw : Integrable w μ) (hF : Tame μ F) (hG : Tame μ G)
    (γ z : ℝ) : (∫ ω, w ω * (γ * F ω + G ω) ∂μ) / z =
      γ * ((∫ ω, w ω * F ω ∂μ) / z) + (∫ ω, w ω * G ω ∂μ) / z := by
  rw [mul_div_assoc', ← add_div, ← integral_const_mul,
    ← integral_add ((hF.integrable hw).const_mul γ) (hG.integrable hw)]
  congr 2
  funext ω
  ring

theorem moments_linear {w : Ω → ℝ} (hw : Integrable w μ) (z : ℝ) {f : Option J → Ω → ℝ}
    (hf : ∀ i, Tame μ (f i)) {F v r : Ω → ℝ} (hF : Tame μ F) (hv : Tame μ v) (γ : ℝ)
    (hr : ∀ ω, r ω = γ * f none ω + v ω) :
    moments (fun G => (∫ ω, w ω * G ω ∂μ) / z) (fun ω => r ω * F ω) (fun i => f (some i)) =
      const γ * lift (moments (fun G => (∫ ω, w ω * G ω ∂μ) / z) F f) +
        moments (fun G => (∫ ω, w ω * G ω ∂μ) / z) (fun ω => v ω * F ω) fun i => f (some i) := by
  ext B
  rw [Series.add_apply, const_mul_apply, moments_lift]
  have h := ratio_linear hw ((hF.mul (hf none)).mul (Tame.prod B fun i => hf (some i)))
    ((hv.mul hF).mul (Tame.prod B fun i => hf (some i))) γ z
  refine Eq.trans ?_ h
  simp only [moments, hr]
  congr 2
  funext ω
  ring

variable (p : Finset J → Prop) [DecidablePred p] (p' : Finset (Option J) → Prop) [DecidablePred p']
  {f : Option J → Ω → ℝ} {F v v' : Ω → ℝ} {γ : ℝ} {k : Fin K} {ξ : Record K}

/-- The noise of the table under the larger density. -/
theorem noise_double (h : ∀ B : Finset J, p' (B.map Function.Embedding.some) ↔ p B)
    (h' : ∀ B : Finset J, p' (insert none (B.map Function.Embedding.some)) → p B)
    (h0 : p ∅) (h1 : p' {none}) (hf : ∀ i, Tame μ (f i)) (hF : Tame μ F) (hv : Tame μ v)
    (hv' : Tame μ v') (hm : T.mass k.val ξ ≠ 0)
    (hs : ∀ ω, T.signal k ξ ω = γ * f none ω + v ω)
    (hr : ∀ ω, T.raw k ξ ω = γ * f none ω + v' ω) :
    noiseTerm p (T.drift k ξ) (moments (T.mean k.val ξ) (fun _ => 1) fun i => f (some i))
        (moments (T.mean k.val ξ) (T.signal k ξ) fun i => f (some i))
        (moments (T.wide k.val ξ) F fun i => f (some i))
        (moments (T.wide k.val ξ) (fun ω => T.raw k ξ ω * F ω) fun i => f (some i)) =
      const γ * lift (T.double p' F f k.val ξ) +
        (corrected p (moments (T.mean k.val ξ) (fun _ => 1) fun i => f (some i))
            (moments (T.wide k.val ξ) (fun ω => v' ω * F ω) fun i => f (some i)) -
          const (T.mean k.val ξ v) * T.double p F (fun i => f (some i)) k.val ξ) -
        (cut p (slope (T.mean k.val ξ v) (moments (T.mean k.val ξ) (fun _ => 1) fun i => f (some i))
            (moments (T.mean k.val ξ) v fun i => f (some i))) +
          const γ * topPart p p' (loga (moments (T.mean k.val ξ) (fun _ => 1) f))) *
          T.double p F (fun i => f (some i)) k.val ξ := by
  have hw := T.density_integrable k.val ξ
  have hw' := T.shadow_integrable k.val ξ
  have h2 : moments (T.mean k.val ξ) (fun _ => 1) f ∅ = 1 :=
    (moments_empty _ _ _).trans (mean_one hm)
  have h3 := moments_linear hw (T.mass k.val ξ) hf (Tame.const 1) hv γ hs
  simp only [mul_one] at h3
  have h4 := moments_linear hw' (T.mass k.val ξ) hf hF hv' γ hr
  have h5 : T.drift k ξ = γ * lift (moments (T.mean k.val ξ) (fun _ => 1) f) ∅ +
      T.mean k.val ξ v := by
    rw [moments_lift, moments_empty]
    simp only [one_mul]
    have h6 := ratio_linear hw (hf none) hv γ (T.mass k.val ξ)
    refine Eq.trans ?_ h6
    simp only [drift, mean, hs]
  have h6 := noise_form p p' h h' h0 h1 (moments (T.mean k.val ξ) (fun _ => 1) f)
    (moments (T.wide k.val ξ) F f) h2 (moments (T.mean k.val ξ) v fun i => f (some i))
    (moments (T.wide k.val ξ) (fun ω => v' ω * F ω) fun i => f (some i)) γ (T.mean k.val ξ v)
  rw [moments_base, moments_base, ← h5] at h6
  rw [double, double]
  refine Eq.trans ?_ h6
  exact congrArg₂ (fun a b => noiseTerm p (T.drift k ξ) _ a _ b) h3 h4

/-- The noise of a single column. -/
theorem noise_column (h : ∀ B : Finset J, p' (B.map Function.Embedding.some) ↔ p B)
    (h' : ∀ B : Finset J, p' (insert none (B.map Function.Embedding.some)) → p B)
    (h0 : p ∅) (h1 : p' {none}) (hf : ∀ i, Tame μ (f i)) (hF : Tame μ F) (hv : Tame μ v)
    (hm : T.mass k.val ξ ≠ 0) (hs : ∀ ω, T.signal k ξ ω = γ * f none ω + v ω) :
    noiseTerm p (T.drift k ξ) (moments (T.mean k.val ξ) (fun _ => 1) fun i => f (some i))
        (moments (T.mean k.val ξ) (T.signal k ξ) fun i => f (some i))
        (moments (T.mean k.val ξ) F fun i => f (some i))
        (moments (T.mean k.val ξ) (fun ω => T.signal k ξ ω * F ω) fun i => f (some i)) =
      const γ * lift (T.column p' F f k.val ξ) +
        (corrected p (moments (T.mean k.val ξ) (fun _ => 1) fun i => f (some i))
            (moments (T.mean k.val ξ) (fun ω => v ω * F ω) fun i => f (some i)) -
          const (T.mean k.val ξ v) * T.column p F (fun i => f (some i)) k.val ξ) -
        (cut p (slope (T.mean k.val ξ v) (moments (T.mean k.val ξ) (fun _ => 1) fun i => f (some i))
            (moments (T.mean k.val ξ) v fun i => f (some i))) +
          const γ * topPart p p' (loga (moments (T.mean k.val ξ) (fun _ => 1) f))) *
          T.column p F (fun i => f (some i)) k.val ξ := by
  have hw := T.density_integrable k.val ξ
  have h2 : moments (T.mean k.val ξ) (fun _ => 1) f ∅ = 1 :=
    (moments_empty _ _ _).trans (mean_one hm)
  have h3 := moments_linear hw (T.mass k.val ξ) hf (Tame.const 1) hv γ hs
  simp only [mul_one] at h3
  have h4 := moments_linear hw (T.mass k.val ξ) hf hF hv γ hs
  have h5 : T.drift k ξ = γ * lift (moments (T.mean k.val ξ) (fun _ => 1) f) ∅ +
      T.mean k.val ξ v := by
    rw [moments_lift, moments_empty]
    simp only [one_mul]
    have h6 := ratio_linear hw (hf none) hv γ (T.mass k.val ξ)
    refine Eq.trans ?_ h6
    simp only [drift, mean, hs]
  have h6 := noise_form p p' h h' h0 h1 (moments (T.mean k.val ξ) (fun _ => 1) f)
    (moments (T.mean k.val ξ) F f) h2 (moments (T.mean k.val ξ) v fun i => f (some i))
    (moments (T.mean k.val ξ) (fun ω => v ω * F ω) fun i => f (some i)) γ (T.mean k.val ξ v)
  rw [moments_base, moments_base, ← h5] at h6
  rw [column, column]
  refine Eq.trans ?_ h6
  exact congrArg₂ (fun a b => noiseTerm p (T.drift k ξ) _ a _ b) h3 h4

end Walk

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder
end
