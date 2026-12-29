module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen.Terminal.Update

/-! An explicit conditional reader at the true spins. Its denominator is a strictly positive marginal density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen

open Critical NonGaussian Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report StatisticalMechanics UniqueCFT.Entropy
open White.Predict (Coord vector)
open Gap.Report (Test)
open scoped Topology
open Finset LayerBridge.Surface
open scoped Classical
open LayerBridge.Exterior (read continuous_read)
local notation "Ω" => SpinConfiguration 2
variable {β : ℝ} {ν : ProbabilityMeasure Ω} {W A B V : Finset Site}
    {F G : Ω → ℝ}
variable (β ν W F)

def numerator (y : Pattern 2 W) :=
  ∫ σ, F σ * conditionalDensity β W σ y ∂ν.toMeasure

def answer (y : Pattern 2 W) := numerator β ν W F y / windowDensity 2 W (β,ν) y

variable {β ν W F}

theorem density_continuous (β : ℝ) (W : Finset Site) :
    Continuous fun p : Ω × Pattern 2 W => conditionalDensity β W p.1 p.2 :=
  (continuous_conditionalDensity 2 W).comp ((continuous_const.prodMk continuous_fst).prodMk
    continuous_snd)

theorem weighted (β : ℝ) (ν : ProbabilityMeasure Ω) (hf : Test F 1) (x : Pattern 2 W) :
    Integrable (fun σ => F σ * conditionalDensity β W σ x) ν.toMeasure := by
  have hc := (density_continuous β W).comp (continuous_id.prodMk (continuous_const (y := x)))
  apply Integrable.mono' (hc.integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)) (hf.1.mul hc.measurable).aestronglyMeasurable
  exact .of_forall fun σ => by
    change ‖F σ * conditionalDensity β W σ x‖ ≤ conditionalDensity β W σ x
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (conditionalDensity_pos β W σ x)]
    exact mul_le_of_le_one_left (conditionalDensity_pos β W σ x).le (hf.2 σ)

theorem test_answer (β : ℝ) (ν : ProbabilityMeasure Ω) (W : Finset Site)
    (hf : Test F 1) : Test (answer β ν W F) 1 := by
  have hm : Measurable (numerator β ν W F) := by
    have h : Measurable (fun p : Ω × Pattern 2 W => F p.1 * conditionalDensity β W p.1 p.2) :=
      (hf.1.comp measurable_fst).mul (density_continuous β W).measurable
    exact (h.stronglyMeasurable.integral_prod_left' (μ := ν.toMeasure)).measurable
  refine ⟨hm.div (windowDensity 2 W (β,ν)).continuous.measurable,fun y => ?_⟩
  have hp := windowDensity_pos β ν y
  rw [answer,abs_div,abs_of_pos hp,div_le_one hp,numerator]
  apply abs_integral_le_integral_abs.trans
  refine integral_mono ((weighted β ν hf y).abs)
    (((density_continuous β W).comp
      (continuous_id.prodMk (continuous_const (y := y)))).integrable_of_hasCompactSupport
      (.of_compactSpace _)) ?_
  intro σ
  change |F σ * conditionalDensity β W σ y| ≤ conditionalDensity β W σ y
  rw [abs_mul,abs_of_pos (conditionalDensity_pos β W σ y)]
  exact mul_le_of_le_one_left (conditionalDensity_pos β W σ y).le (hf.2 σ)

theorem read_test {q : Pattern 2 W → ℝ} (hq : Test q 1) :
    Test (q ∘ read W) 1 := hq.comp (continuous_read W).measurable

theorem read_depends {q : Pattern 2 W → ℝ} :
    DependsOn (q ∘ read W) (W : Set Site) :=
  fun _ _ h => congrArg q (funext fun i => h i.val i.property)

private theorem expand (hν : IsFreeBoundaryState β ν) (hf : Test F 1)
    (ha : Disjoint A W) (hd : DependsOn F (A : Set Site))
    {g : Pattern 2 W → ℝ} (hg : Test g 1) :
    (∫ σ, F σ * g (read W σ) ∂ν.toMeasure) =
      ∫ y, numerator β ν W F y * g y ∂reference 2 W := by
  let L := fun σ y => F σ * g y * conditionalDensity β W σ y
  have hi : Integrable L.uncurry (ν.toMeasure.prod (reference 2 W)) := by
    refine Integrable.mono' ((density_continuous β W).integrable_of_hasCompactSupport
      (.of_compactSpace _)) ?_ (.of_forall fun p => ?_)
    · exact (((hf.1.comp measurable_fst).mul (hg.1.comp measurable_snd)).mul
        (density_continuous β W).measurable).aestronglyMeasurable
    · change ‖F p.1 * g p.2 * conditionalDensity β W p.1 p.2‖ ≤ _
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (conditionalDensity_pos β W p.1 p.2)]
      exact mul_le_of_le_one_left (conditionalDensity_pos β W p.1 p.2).le
        ((abs_mul _ _).trans_le ((mul_le_of_le_one_right (abs_nonneg _) (hg.2 _)).trans (hf.2 _)))
  have hu := inRegion_of_gibbs (free_isGibbs hν) W W (Finset.Subset.refl _)
  refine (hu.integral ((hf.mul (read_test hg)).integrable _)).trans ?_
  refine Eq.trans (b := ∫ σ, ∫ y, L σ y ∂reference 2 W ∂ν.toMeasure) ?_ ?_
  · apply integral_congr_ae
    filter_upwards with σ
    refine (update_eq β W (hf.mul (read_test hg)).1 σ).trans ?_
    refine integral_congr_ae (.of_forall fun y => ?_)
    have he : F (fillRegion W σ y) = F σ :=
      hd fun i hi => by simp only [fillRegion,dite_eq_right (disjoint_left.mp ha hi)]
    have hr : read W (fillRegion W σ y) = y := by
      funext i
      simp [LayerBridge.Exterior.read,fillRegion]
    simp only [Function.comp_apply]
    rw [he,hr]
  · rw [integral_integral_swap hi]
    simp only [L,numerator, mul_right_comm (F _) (g _),integral_mul_const]

theorem projects (hν : IsFreeBoundaryState β ν) (hf : Test F 1)
    (ha : Disjoint A W) (hd : DependsOn F (A : Set Site)) :
    Projects ν W F (answer β ν W F ∘ read W) := by
  intro H hh hu
  obtain ⟨τ,_⟩ := (ae_of_all ν.toMeasure fun _ => True.intro).exists
  let g := fun y => H (fillRegion W τ y)
  have hg : Test g 1 := hh.comp (continuous_fill W τ).measurable
  have hg' : H = g ∘ read W := by
    funext σ
    exact hu fun i hi => by simp [fillRegion,show i ∈ W from hi,LayerBridge.Exterior.read]
  let K := answer β ν W F
  have hm (k : Pattern 2 W → ℝ) (hk : Test k 1) :
      (∫ σ, k (read W σ) ∂ν.toMeasure) =
      ∫ y, windowDensity 2 W (β,ν) y * k y ∂reference 2 W := by
    have ht : Test (fun _ : Ω => (1:ℝ)) 1 := ⟨measurable_const,fun _ => by simp⟩
    simpa only [one_mul,numerator,windowDensity_apply] using!
      expand hν ht (show Disjoint ∅ W by simp)
        (show DependsOn (fun _ : Ω => (1:ℝ)) (↑(∅ : Finset Site) : Set Site) from
          fun {_ _} _ => rfl) hk
  rw [hg']
  refine (expand hν hf ha hd hg).trans ?_
  have hb := (test_answer β ν W hf).mul hg
  refine Eq.trans ?_ (hm (fun y => K y * g y) (by simpa only [one_mul] using hb)).symm
  apply integral_congr_ae
  filter_upwards with y
  rw [← mul_assoc]
  simp only [K,answer,mul_div_cancel₀ _ (windowDensity_pos β ν y).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen
end
