module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian.Benefit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare.Window
import Mathlib.Tactic.Linarith

/-! All surviving magnetic windows are read from one actual white table.
The old channels are first compared to conditional clips, which can then
be tested using the true unsmoothed spin windows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface
open Equator.Window
open Equator.Window.Ramp.Budget.Trial.Relay
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open Stress.Fixed.Construction.Trim (clip clip_bound)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Gap.Report (Test)
open Report.White.Predict (Coord noisy measurable_noisy)
open Screen (output)
open Energy
open Energy.Answer (tableBenefit)
open NonGaussian (boxSum)
open scoped Real

local notation "Ω" => SpinConfiguration 2

private theorem sum_color {ι : Type} [Fintype ι] (c : ι → ℝ) :
    (∑ i, ∑ _ : Fin 2, c i) / 2 = ∑ i, c i := by
  simp only [Fin.sum_univ_two, Finset.sum_add_distrib]
  ring

private theorem noise_clip_error (ν : ProbabilityMeasure Ω) {X : ℝ} {W : Ramp.Panel}
    {a : Ω → ℝ} {g : Report.Gaussian.Table (Coord W) → ℝ} {M p q : ℝ}
    (ha : Test a M) (hg : Test g 1)
    (hp : (∫ z, |g (noisy X W z) - a z.1| ∂ν.toMeasure.prod (Report.Gaussian.law (Coord W))) ≤ p)
    (hq : (∫ σ, |a σ - clip 1 (a σ)| ∂ν.toMeasure) ≤ q) :
    (∫ z, |clip 1 (a z.1) - g (noisy X W z)| ∂ν.toMeasure.prod (Report.Gaussian.law (Coord W))) ≤ p+q := by
  let μ := ν.toMeasure.prod (Report.Gaussian.law (Coord W))
  let e (z : Ω × Report.Gaussian.Table (Coord W)) := a z.1
  let h (z : Ω × Report.Gaussian.Table (Coord W)) := g (noisy X W z)
  let c (z : Ω × Report.Gaussian.Table (Coord W)) := clip 1 (e z)
  have ht : Test c 1 := ⟨clip_lipschitz.continuous.measurable.comp (ha.1.comp measurable_fst),
    fun _ => clip_bound zero_le_one _⟩
  have he : Test e M := ha.comp measurable_fst
  have hh : Test h 1 := hg.comp (measurable_noisy X W)
  have hi (f₁ f₂ : Ω × Report.Gaussian.Table (Coord W) → ℝ) {A B : ℝ}
      (h₁ : Test f₁ A) (h₂ : Test f₂ B) :
      Integrable (fun z => |f₁ z - f₂ z|) μ := ((h₁.integrable μ).sub (h₂.integrable μ)).abs
  have hf : MeasurePreserving Prod.fst μ ν.toMeasure := measurePreserving_fst
  have hmap := integral_map (μ := μ) hf.measurable.aemeasurable
    (ha.1.sub (clip_lipschitz.continuous.measurable.comp ha.1)).abs.aestronglyMeasurable
  rw [hf.map_eq] at hmap
  have H := integral_mono (hi c h ht hh) ((hi h e hh he).add (hi e c he ht))
    (fun z => show |c z-h z| ≤ |h z-e z|+|e z-c z| by
      rw [abs_sub_comm (c z)]
      exact abs_sub_le _ _ _)
  refine H.trans ?_
  erw [integral_add (hi h e hh he) (hi e c he ht), ← hmap]
  exact add_le_add hp hq

theorem packet (ht : Current.BoundedTwist) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (b : Length.Band) (R : ℕ), (R:ℝ)*m b ≤ 1 →
      ∀ (s θ : ℝ), 0 < s → 0 ≤ θ →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (o : ι → Site) (l : ι → ℕ)
        (U : Finset Site), (∀ i, offset (o i) (l i) ⊆ U) →
      (∀ i, 1 ≤ l i ∧ l i ≤ R) →
      (Pairwise fun i j => Disjoint (move (o i) (box (2*l i)))
        (neighborhood (move (o j) (box (2*l j))))) →
      ∀ (f : Ω → ℝ), Test f 1 →
      (∀ i, DependsOn f (↑(move (o i) (box (2*l i))) : Set Site)ᶜ) →
      (∀ i j, Test (fun σ => θ * Compare.Window.pilot b (o i) (l i) σ j) 1) →
      ∀ (q : (ι → Energy.Answer.Bit) → ℝ), (∀ a, |q a| ≤ 1) →
      let ν := XY.freeState b
      let X := boxSum ν R
      let W := Belt.table s U
      ∃ Q : Report.Gaussian.Table (Coord W) → ℝ, Test Q 1 ∧
        |(∫ σ, f σ * score (fun i j => θ * Compare.Window.pilot b (o i) (l i) σ j) q ∂ν.toMeasure) -
          ∫ σ, f σ * output X W Q σ ∂ν.toMeasure| ≤
          ∑ i, (θ * √(C * ((R:ℝ)/l i)^3/s) + 3*C*θ^(2*k)) := by
  obtain ⟨A,hA,hnoise⟩ := replacement_error ht k hk
  obtain ⟨B,_,hclip⟩ := clip_moment ht k hk
  let C := max A B
  refine ⟨C,hA.trans (le_max_left ..),?_⟩
  intro b R hm s θ hs hθ ι _ _ o l U hU hL hp f hf hfD hpilot q hq ν X W
  let D (i : ι) := move (o i) (box (2*l i))
  let F (i : ι) := offset (o i) (l i)
  let a (i : ι) := 1 / leg ν (l i)
  let raw (σ : Ω) (i : ι) (j : Fin 2) := θ * reading (F i) (a i) σ j
  let v (σ : Ω) (i : ι) (j : Fin 2) := clip 1 (raw σ i j)
  let w (σ : Ω) (i : ι) (j : Fin 2) := update b (D i) (fun τ => v τ i j) σ
  let y (σ : Ω) (i : ι) (j : Fin 2) := θ * Compare.Window.pilot b (o i) (l i) σ j
  let g (z : Report.Gaussian.Table (Coord W)) (i : ι) (j : Fin 2) :=
    clipped X s (hU i) (a i) θ j z
  let T := θ^(2*k)
  let N (i : ι) := θ * √(C*((R:ℝ)/l i)^3/s)
  let Q := fun z => score (g z) q
  have hcont (i : ι) (j : Fin 2) : Continuous (fun σ => raw σ i j) := continuous_const.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (continuous_reading (F i) (a i)))
  have hcont' (i : ι) (j : Fin 2) : Continuous (fun σ => v σ i j) :=
    clip_lipschitz.continuous.comp (hcont i j)
  have hraw (i : ι) (j : Fin 2) : Test (fun σ => raw σ i j) (θ * |a i|) := by
    refine ⟨(hcont i j).measurable, fun σ => ?_⟩
    have hn : |reading (F i) (a i) σ j| ≤ ‖reading (F i) (a i) σ‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (reading (F i) (a i) σ) j
    change |θ * reading (F i) (a i) σ j| ≤ _
    rw [abs_mul, abs_of_nonneg hθ]
    exact mul_le_mul_of_nonneg_left (hn.trans (norm_reading (F i) (a i) σ)) hθ
  have hv (i : ι) (j : Fin 2) : Test (fun σ => v σ i j) 1 :=
    ⟨(hcont' i j).measurable,fun _ => clip_bound zero_le_one _⟩
  have hw (i : ι) (j : Fin 2) : Test (fun σ => w σ i j) 1 := update_test b (D i) (hv i j)
  have hg (i : ι) (j : Fin 2) : Test (fun z => g z i j) 1 := clipped_test X s (hU i) (a i) θ j
  have hD (i : ι) : F i ⊆ D i :=
    (offset_subset (o i) (l i)).trans (cube_inside (o i) (by omega))
  have hlocal (i : ι) (j : Fin 2) :
      DependsOn (fun σ => v σ i j) (D i : Set Site) := by
    intro σ τ he
    exact congrArg (fun z : SpinSpace 2 => clip 1 (θ*z j))
      (reading_congr (fun x hx => he x (hD i hx)) (a i))
  have hν (i : ι) : Updates b (D i) ν := inRegion_of_gibbs
    (free_isGibbs (XY.freeState_free (Length.in_band b.property).1.le)) (D i) (D i) le_rfl
  have heq (i : ι) (j : Fin 2) :
      (fun σ => y σ i j) = update b (D i) (fun τ => raw τ i j) := by
    funext σ
    change _ = ∫ τ, θ * reading (F i) (a i) τ j ∂(updateLaw b (D i) σ).toMeasure
    rw [integral_const_mul]
    rfl
  have hclip' (i : ι) (j : Fin 2) :
      (∫ σ, |raw σ i j-v σ i j| ∂ν.toMeasure) ≤ C*T :=
    (hclip b (o i) (l i) θ j (hL i).1 (Length.window_mono (Length.in_band b.property) (hL i).2 hm)
      hθ).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg hθ _))
  have hbefore (i j : ι) (h : i ≠ j) (k : Fin 2) :
      DependsOn (fun σ => v σ j k) (D i : Set Site)ᶜ := by
    apply (hlocal j k).mono
    intro x hx hi
    exact Finset.disjoint_left.mp (hp h) hi (subset_neighborhood _ hx)
  have hafter (i j : ι) (h : i ≠ j) (k : Fin 2) :
      DependsOn (update b (D j) (fun σ => v σ j k)) (D i : Set Site)ᶜ := by
    intro σ τ he
    exact update_on_boundary b (fun x hx => he x (fun hi =>
      Finset.disjoint_left.mp (hp h) hi (Finset.mem_sdiff.mp hx).1)) (hcont' j k)
      (fun _ _ hz => hlocal j k (fun x hx => hz x (subset_neighborhood _ hx)))
  have hbridge : (∫ σ, f σ * score (v σ) q ∂ν.toMeasure) =
      ∫ σ, f σ * score (w σ) q ∂ν.toMeasure := score_update hv hf hν hbefore hafter hfD
  have h₁ (i : ι) (j : Fin 2) : (∫ σ, |y σ i j - w σ i j| ∂ν.toMeasure) ≤ C*T := by
    have he := update_clip_error (hν i) (hcont i j)
    simp_rw [fun σ => congrFun (heq i j) σ]
    exact he.trans (hclip' i j)
  have hstep₁ : |(∫ σ, f σ * score (y σ) q ∂ν.toMeasure) -
      ∫ σ, f σ * score (v σ) q ∂ν.toMeasure| ≤ ∑ i : ι, C*T := by
    rw [hbridge, ← sum_color (fun _ : ι => C*T)]
    exact (score_integral_error ν.toMeasure hpilot hw hf hq).trans
      (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        h₁ i j) (by norm_num))
  have h₂ (i : ι) (j : Fin 2) :
      (∫ p, |v p.1 i j - g (noisy X W p) i j| ∂ν.toMeasure.prod (Report.Gaussian.law (Coord W))) ≤
        N i + (2*C)*T := by
    have hn := hnoise b (o i) (l i) R (hL i).1 (hL i).2 hm s hs U (hU i) θ hθ j
    have hn' : (∫ p, |g (noisy X W p) i j - raw p.1 i j|
        ∂ν.toMeasure.prod (Report.Gaussian.law (Coord W))) ≤ N i + C*T := by
      refine hn.trans (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hθ)
        (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg hθ _)))
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)) hs.le
    exact (noise_clip_error ν (hraw i j) (hg i j) hn' (hclip' i j)).trans_eq (by ring)
  have hstep₂ : |(∫ σ, f σ * score (v σ) q ∂ν.toMeasure) -
      ∫ σ, f σ * output X W Q σ ∂ν.toMeasure| ≤ ∑ i, (N i + (2*C)*T) := by
    rw [← sum_color (fun i => N i + (2*C)*T)]
    exact score_report ν hv hg hf hq h₂
  refine ⟨Q,score_test hg hq,(abs_sub_le _ _ _).trans ((add_le_add hstep₁ hstep₂).trans_eq ?_)⟩
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by dsimp only [N, T]; ring)

theorem packet_benefit (ht : Current.BoundedTwist) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (b : Length.Band) (R : ℕ), (R:ℝ)*m b ≤ 1 →
      ∀ (s θ : ℝ), 0 < s → 0 ≤ θ →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (o : ι → Site) (l : ι → ℕ)
        (U : Finset Site), (∀ i, offset (o i) (l i) ⊆ U) →
      (∀ i, 1 ≤ l i ∧ l i ≤ R) →
      (Pairwise fun i j => Disjoint (move (o i) (box (2*l i)))
        (neighborhood (move (o j) (box (2*l j))))) →
      ∀ (f : Ω → ℝ), Test f 1 →
      (∀ i, DependsOn f (↑(move (o i) (box (2*l i))) : Set Site)ᶜ) →
      (∀ i j, Test (fun σ => θ * Compare.Window.pilot b (o i) (l i) σ j) 1) →
      let ν := XY.freeState b
      let X := boxSum ν R
      let W := Belt.table s U
      ∃ Q : Report.Gaussian.Table (Coord W) → ℝ, Test Q 1 ∧
        tableBenefit ν.toMeasure ∅ f (fun i => Compare.Window.pilot b (o i) (l i)) θ ≤
          2 * (∫ σ, f σ * output X W Q σ ∂ν.toMeasure) +
          2 * ∑ i, (θ * √(C * ((R:ℝ)/l i)^3/s) + 3*C*θ^(2*k)) := by
  obtain ⟨C,hC,h⟩ := packet ht k hk
  refine ⟨C,hC,?_⟩
  intro b R hm s θ hs hθ ι _ _ o l U hU hL hp f hf hfD hpilot ν X W
  let M (i : ι) := Compare.Window.pilot b (o i) (l i)
  obtain ⟨q,hq,he⟩ := benefit_score (m := M) ν.toMeasure hf hpilot
  obtain ⟨Q,hQ,herr⟩ := h b R hm s θ hs hθ o l U hU hL hp f hf hfD hpilot q hq
  refine ⟨Q,hQ,?_⟩
  rw [← he] at herr
  have hn : 0 ≤ tableBenefit ν.toMeasure ∅ f M θ :=
    Finset.sum_nonneg (fun _ _ => benefit_nonneg _ _ _)
  linarith only [(le_abs_self _).trans herr, hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian
