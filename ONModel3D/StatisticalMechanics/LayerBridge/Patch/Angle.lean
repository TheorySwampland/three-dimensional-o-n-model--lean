module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Amplitude
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Direction
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Prediction

/-! The angular test averaged first over the two sign fields at fixed
squares and then over the aligned square law, os/vector/patch.md, lines 7–18 and 41. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open scoped unitInterval

variable (β : ℝ) (D : Finset Site)

def angular (ρ c d : Site → ℝ) (t : ↥D → I) (F : C(↥D → Circle, ℝ)) : ℝ :=
  mean β D (Amplitude.profile ρ c t) fun b =>
    mean β D (Amplitude.profile ρ d (AxialComparison.otherBlock t)) fun e =>
      F (Amplitude.direction t b e)

private theorem continuous_mean_param {X : Type} [TopologicalSpace X]
    {z : X → Site → ℝ} {G : X → Sign.Assignment D → ℝ}
    (hz : Continuous z) (hG : ∀ b, Continuous (fun x => G x b)) :
    Continuous (fun x => mean β D (z x) (G x)) := by
  apply continuous_finsetSum
  intro b _
  have hp : Continuous (fun a => Amplitude.prob β a b) :=
    (Amplitude.continuous_w β b).div (Amplitude.continuous_mass β D)
      (fun a => (Amplitude.mass_pos β D a).ne')
  exact (hG b).mul (hp.comp hz)

theorem continuous_angular_param {X : Type} [TopologicalSpace X]
    {ρ c d : X → Site → ℝ} {t : X → ↥D → I} {F : X → C(↥D → Circle, ℝ)}
    (hρ : Continuous ρ) (hc : Continuous c) (hd : Continuous d) (ht : Continuous t)
    (hF : Continuous F) :
    Continuous (fun x => angular β D (ρ x) (c x) (d x) (t x) (F x)) := by
  unfold angular
  refine continuous_mean_param β D (Amplitude.continuous_profile_param hρ hc ht) fun b => ?_
  refine continuous_mean_param β D (Amplitude.continuous_profile_param hρ hd
    (AxialComparison.continuous_otherBlock.comp ht)) fun e => ?_
  exact hF.eval ((Amplitude.continuous_direction b e).comp ht)

theorem continuous_angular (ρ c d : Site → ℝ) (F : C(↥D → Circle, ℝ)) :
    Continuous (fun t => angular β D ρ c d t F) :=
  continuous_angular_param β D continuous_const continuous_const continuous_const
    continuous_id continuous_const

theorem angular_mono (ρ c d : Site → ℝ) (t : ↥D → I) :
    Monotone (angular β D ρ c d t) := by
  intro F G h
  refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right ?_ (Amplitude.prob_pos _ _ b).le
  exact Finset.sum_le_sum fun e _ =>
    mul_le_mul_of_nonneg_right (h _) (Amplitude.prob_pos _ _ e).le

theorem angular_const (ρ c d : Site → ℝ) (t : ↥D → I) (r : ℝ) :
    angular β D ρ c d t (ContinuousMap.const _ r) = r := by
  simp only [angular, mean, ContinuousMap.const_apply, ← Finset.mul_sum, Amplitude.sum_prob, mul_one]

def alignedMean (ρ : Site → ℝ) (F : C(↥D → Circle, ℝ)) : ℝ :=
  ∫ t, angular β D ρ ρ 0 t F ∂(squareLaw β D ρ).toMeasure

theorem continuous_alignedMean_param {X : Type} [TopologicalSpace X]
    {ρ : X → Site → ℝ} {F : X → C(↥D → Circle, ℝ)} (hρ : Continuous ρ) (hF : Continuous F) :
    Continuous (fun x => alignedMean β D (ρ x) (F x)) := by
  let G (x : X) : C(↥D → I, ℝ) := ⟨_, continuous_angular β D (ρ x) (ρ x) 0 (F x)⟩
  have he (x : X) : alignedMean β D (ρ x) (F x) =
      Amplitude.mean D (Amplitude.aligned β D (ρ x)) (G x) :=
    integral_squareLaw β D (ρ x) (G x)
  simp_rw [he, Amplitude.mean]
  have hr := hρ.comp (continuous_fst (Y := ↥D → I))
  have hg : Continuous (fun p : X × (↥D → I) => G p.1 p.2) :=
    continuous_angular_param β D hr hr continuous_const continuous_snd (hF.comp continuous_fst)
  have hw : Continuous (fun p : X × (↥D → I) => Amplitude.aligned β D (ρ p.1) p.2) :=
    ((Amplitude.continuous_mass β D).comp
      (Amplitude.continuous_profile_param hr hr continuous_snd)).mul
    ((Amplitude.continuous_mass β D).comp (Amplitude.continuous_profile_param hr continuous_const
      (AxialComparison.continuous_otherBlock.comp continuous_snd)))
  have hi (g : X → (↥D → I) → ℝ) (hc : Continuous g.uncurry) :
      Continuous (fun x => ∫ t, g x t ∂Amplitude.prior D) :=
    continuousOn_univ.mp (continuousOn_integral_of_compact_support (f := g) isCompact_univ
      hc.continuousOn (fun _ t _ ht => (ht (Set.mem_univ t)).elim))
  exact (hi (fun x t => G x t * Amplitude.aligned β D (ρ x) t) (hg.mul hw)).div
    (hi (fun x => Amplitude.aligned β D (ρ x)) hw)
    (fun x => (Amplitude.positive_integral AxialComparison.amplitudePrior
      (Amplitude.continuous_density β D (ρ x) (ρ x) 0)
      (Amplitude.density_pos β D (ρ x) (ρ x) 0)).ne')

theorem continuous_alignedMean (F : C(↥D → Circle, ℝ)) :
    Continuous (fun ρ => alignedMean β D ρ F) :=
  continuous_alignedMean_param β D continuous_id continuous_const

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
