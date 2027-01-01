module

public import NonzeroQFT.HankelSpectrum
public import NonzeroQFT.HankelLaplace

/-! Bounded positive Hankel sequences give half-plane extensions at the pointwise limit, even without a common bound on the approximants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth

open Filter MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive hankelDiff exists_hausdorff_moments)
open scoped Topology

def Extends (F : ℝ → ℝ) : Prop :=
  ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {z : ℂ | 0 < z.re} ∧
    (∀ t : ℝ, 0 ≤ t → G t = (F t : ℂ)) ∧ ∀ z : ℂ, 0 < z.re → ‖G z‖ ≤ F 0

theorem difference_limit {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (h : ∀ j, Tendsto (fun n => f n j) atTop (𝓝 (g j))) (m : ℕ) (j : ℕ) :
    Tendsto (fun n => (hankelDiff^[m]) (f n) j) atTop (𝓝 ((hankelDiff^[m]) g j)) := by
  induction m generalizing j with
  | zero => exact h j
  | succ m ih =>
    simp only [Function.iterate_succ_apply',hankelDiff]
    exact (ih j).sub (ih (j+1))

def Spectral (F : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → HankelPositive (fun j => F (j/(k:ℝ))) ∧
    ∃ C : ℝ, ∀ j : ℕ, |F (j/(k:ℝ))| ≤ C

theorem extend {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hf : ∀ᶠ n in atTop, Spectral (f n))
    (ht : ∀ t : ℝ, 0 ≤ t → Tendsto (fun n => f n t) atTop (𝓝 (F t)))
    (hc : ContinuousOn F (Set.Ici 0)) : Extends F := by
  suffices h : ∀ k : ℕ, 0 < k → ∃ μ : FiniteMeasure (Set.Icc (0:ℝ) 1),
      ∀ j : ℕ, (∫ x, (x:ℝ)^j ∂μ.toMeasure) = F (j/(k:ℝ)) by
    obtain ⟨_,G,_,hG,he,hb⟩ := NonzeroQFT.exists_laplaceExtension_of_meshMoments hc h
    exact ⟨G,hG,he,fun z hz => (hb z hz).1.trans (hb z hz).2⟩
  intro k hk
  refine exists_hausdorff_moments _ fun m j =>
    ge_of_tendsto (difference_limit (f := fun n i => f n (i/(k:ℝ)))
      (fun i => ht _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) m j) ?_
  filter_upwards [hf] with n hn
  exact (hn k hk).1.completeMonotone (hn k hk).2 m j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth
end
