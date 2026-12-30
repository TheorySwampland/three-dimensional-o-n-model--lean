module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Likelihood
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Cut
import all ONModel3D.StatisticalMechanics.FiniteDLR
import ONModel3D.StatisticalMechanics.LayerChain.Marginal
import ONModel3D.StatisticalMechanics.PhaseDiagram.Influence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The information of a small piece about its surroundings, read in a
reference law with some known spins. Its positive part costs at most one
more than the conditional mutual information. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory StatisticalMechanics NonGaussian
open LayerBridge.Exterior (read continuous_read)
open LayerBridge.Surface (InRegion)
open Stress.Fixed.Construction.Displacement.Report
open Stress.Fixed.Construction.Displacement.Report.Layer
open Scaling.Equator.Window.Ramp.Budget (actual positive continuous_actual log_integrable)
local notation "Ω" => SpinConfiguration 2

variable {π : ProbabilityMeasure Ω} {W J N U V : Finset Site} {σ : Ω}

/-- Density of the spins on U given the spins on J only. -/
def known (π : ProbabilityMeasure Ω) (J U : Finset Site) (σ : Ω) : ℝ :=
  actual π (J ∪ U) σ / actual π J σ

theorem known_pos (π : ProbabilityMeasure Ω) (J U : Finset Site) (σ : Ω) : 0 < known π J U σ :=
  div_pos (positive _ _ _) (positive _ _ _)

theorem continuous_known (π : ProbabilityMeasure Ω) (J U : Finset Site) : Continuous (known π J U) :=
  (continuous_actual π _).div (continuous_actual π J) fun _ => (positive _ _ _).ne'

theorem actual_known (π : ProbabilityMeasure Ω) (U : Finset Site) : DependsOn (actual π U) (U : Set Site) :=
  fun _ _ h => congrArg (windowDensity 2 U (betaChi,π)) (funext fun x => h x.val x.property)

theorem known_mass (hπ : InRegion betaChi (J ∪ U) π) (hd : Disjoint J U) (σ : Ω) :
    (∫ ξ, known π J U (fillRegion U σ ξ) ∂reference 2 U) = 1 := by
  let w := windowDensity 2 (J ∪ U) (betaChi,π)
  let w₀ := windowDensity 2 J (betaChi,π)
  let j (ζ : Pattern 2 J) (ξ : Pattern 2 U) := read (J ∪ U) (fillRegion J (fillRegion U σ ξ) ζ)
  have hj (ζ ξ) : joinPattern hd ζ ξ = j ζ ξ := by
    funext x
    rcases Finset.mem_union.mp x.property with hx | hx
    · have h₁ : j ζ ξ x = ζ ⟨x.val,hx⟩ := dite_eq_left hx
      exact (join_left hd ζ ξ hx x.property).trans h₁.symm
    · have hn : x.val ∉ J := fun hh => Finset.disjoint_left.mp hd hh hx
      have h₁ : j ζ ξ x = ξ ⟨x.val,hx⟩ := (dite_eq_right hn).trans (dite_eq_left hx)
      exact (join_right hd ζ ξ hx x.property).trans h₁.symm
  have hc : Continuous fun p : Pattern 2 J × Pattern 2 U => w (j p.1 p.2) :=
    w.continuous.comp ((continuous_read (J ∪ U)).comp ((continuous_fillRegion J).comp
      (((continuous_fill U σ).comp continuous_snd).prodMk continuous_fst)))
  let H (ζ : Pattern 2 J) := ∫ ξ, w (j ζ ξ) ∂reference 2 U
  have hH : Continuous H := by
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := reference 2 U) (f := fun ζ ξ => w (j ζ ξ)) hc isCompact_univ
  have : (reference 2 J).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure (fun _ : ↥J => sphereLaw 2)
  have he : H = w₀ := by
    refine LayerChain.eq_of_density_tests (reference 2 J) hH w₀.continuous fun F => ?_
    let r : C(Pattern 2 (J ∪ U),Pattern 2 J) :=
      ⟨fun η x => η ⟨x.val,Finset.mem_union_left U x.property⟩,continuous_pi fun _ => continuous_apply _⟩
    have h₁ := integral_windowDensity (hπ _ (Finset.Subset.refl _)).window (F.comp r)
    have h₂ := integral_windowDensity (hπ J Finset.subset_union_left).window F
    let G (η : Pattern 2 (J ∪ U)) := F (r η) * w η
    have h₃ : (∫ η, G η ∂reference 2 (J ∪ U)) = ∫ ζ, ∫ ξ, G (joinPattern hd ζ ξ) ∂reference 2 U ∂reference 2 J :=
      split_integral hd (((F.continuous.comp r.continuous).mul w.continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _))
    refine Eq.trans ?_ (h₃.symm.trans (h₁.symm.trans h₂))
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    change F ζ * (∫ ξ, w (j ζ ξ) ∂reference 2 U) = ∫ ξ, F (r (joinPattern hd ζ ξ)) * w (joinPattern hd ζ ξ) ∂reference 2 U
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    have hr : r (joinPattern hd ζ ξ) = ζ := funext fun x => join_left hd ζ ξ x.property _
    dsimp only
    rw [hr,hj]
  have hf (ξ : Pattern 2 U) : known π J U (fillRegion U σ ξ) = w (j (read J σ) ξ) / w₀ (read J σ) := by
    have h₁ : read J (fillRegion U σ ξ) = read J σ := funext fun x =>
      dite_eq_right fun hh => Finset.disjoint_left.mp hd x.property hh
    have h₂ : read (J ∪ U) (fillRegion U σ ξ) = j (read J σ) ξ := by
      funext x
      by_cases hx : x.val ∈ J
      · have hn : x.val ∉ U := fun hh => Finset.disjoint_left.mp hd hx hh
        have a₁ : read (J ∪ U) (fillRegion U σ ξ) x = σ x.val := dite_eq_right hn
        have a₂ : j (read J σ) ξ x = σ x.val := dite_eq_left hx
        exact a₁.trans a₂.symm
      · have a₂ : j (read J σ) ξ x = read (J ∪ U) (fillRegion U σ ξ) x := dite_eq_right hx
        exact a₂.symm
    change w (read (J ∪ U) (fillRegion U σ ξ)) / w₀ (read J (fillRegion U σ ξ)) = _
    rw [h₁,h₂]
  simp only [hf,integral_div]
  change H (read J σ) / _ = 1
  rw [he]
  exact div_self (windowDensity_pos _ _ _).ne'

theorem normal_known (hπ : InRegion betaChi (J ∪ U) π) (hU : U ⊆ V) (hJ : Disjoint J V) :
    Normal V U (known π J U) := by
  refine ⟨continuous_known π J U,fun σ => (known_pos π J U σ).le,fun σ τ h => ?_,
    fun σ => (known_mass hπ (hJ.mono_right hU) σ).le⟩
  have hj (x : Site) (hx : x ∈ J) : σ x = τ x := h x fun hh =>
    Finset.disjoint_left.mp hJ hx (Finset.mem_sdiff.mp hh).1
  have hu (x : Site) (hx : x ∈ U) : σ x = τ x := h x fun hh => (Finset.mem_sdiff.mp hh).2 hx
  exact congrArg₂ (· / ·) (actual_known π (J ∪ U) fun x hx => (Finset.mem_union.mp hx).elim (hj x) (hu x))
    (actual_known π J fun x hx => hj x hx)

/-- Likelihood of the piece U given all spins off N against its likelihood given J. -/
def gain (π : ProbabilityMeasure Ω) (N J U : Finset Site) (σ : Ω) : ℝ :=
  Real.log (cond N U σ / known π J U σ)

theorem continuous_gain (π : ProbabilityMeasure Ω) (N J U : Finset Site) : Continuous (gain π N J U) :=
  ((continuous_cond N U).div (continuous_known π J U) fun σ => (known_pos π J U σ).ne').log
    fun σ => (div_pos (cond_pos N U σ) (known_pos π J U σ)).ne'

theorem integral_gain (hW : InRegion betaChi W π) (hN : neighborhood N ⊆ W) (hJ : J ⊆ W)
    (hd : Disjoint J N) (hU : U ⊆ N) :
    (∫ σ, gain π N J U σ ∂π.toMeasure) = Layer.cmi π J U (W \ (J ∪ N)) := by
  let Q := W \ (J ∪ N)
  have hN' := (subset_neighborhood N).trans hN
  have hn : ∀ x ∈ J, x ∉ N := fun x hx => Finset.disjoint_left.mp hd hx
  have hdiv (V : Finset Site) : neighborhood (N \ V) ⊆ W :=
    (Ramp.neighbors Finset.sdiff_subset).trans hN
  have h₁ : W \ (J ∪ Q) = N := by ext x; grind
  have h₂ : W \ (J ∪ U ∪ Q) = N \ U := by ext x; grind
  have f₁ (σ) := Scaling.Equator.Window.Ramp.Shell.factor hW (Finset.Subset.refl W)
    (show J ∪ Q ⊆ W by grind) (by rw [h₁]; exact hN) σ
  have f₂ (σ) := Scaling.Equator.Window.Ramp.Shell.factor hW (Finset.Subset.refl W)
    (show J ∪ U ∪ Q ⊆ W by grind) (by rw [h₂]; exact hdiv U) σ
  simp only [h₁,h₂] at f₁ f₂
  have hg (σ : Ω) : gain π N J U σ = Real.log (actual π (J ∪ U ∪ Q) σ) - Real.log (actual π (J ∪ Q) σ) -
      (Real.log (actual π (J ∪ U) σ) - Real.log (actual π J σ)) := by
    have he : cond N U σ = actual π (J ∪ U ∪ Q) σ / actual π (J ∪ Q) σ := by
      have h := (f₁ σ).symm.trans (f₂ σ)
      have a₁ := density_pos (N \ U) σ
      have a₂ := positive π (J ∪ Q) σ
      rw [cond,div_eq_div_iff a₁.ne' a₂.ne']
      linarith only [h]
    rw [gain,he,known,Real.log_div (div_pos (positive ..) (positive ..)).ne' (div_pos (positive ..) (positive ..)).ne',
      Real.log_div (positive ..).ne' (positive ..).ne',Real.log_div (positive ..).ne' (positive ..).ne']
  have hi (V : Finset Site) := log_integrable π V
  simp only [hg]
  rw [integral_sub ((hi _).sub' (hi _)) ((hi _).sub' (hi _)),integral_sub (hi _) (hi _),integral_sub (hi _) (hi _)]
  unfold Layer.cmi marginalEntropy
  change _ = _ + _ - _ - _
  simp only [actual]
  ring

theorem gain_mean (hW : InRegion betaChi W π) (hN : neighborhood N ⊆ W) (hJ : J ⊆ W)
    (hd : Disjoint J N) (hU : U ⊆ N) :
    (∫ σ, max (gain π N J U σ) 0 ∂π.toMeasure) ≤ Layer.cmi π J U (W \ (J ∪ N)) + 1 := by
  have hN' := (subset_neighborhood N).trans hN
  have hp := (normal_known (hW.mono (Finset.union_subset hJ (hU.trans hN'))) hU hd).mean hU (hW.mono hN')
  have hr (σ : Ω) : 0 < known π J U σ / cond N U σ := div_pos (known_pos ..) (cond_pos ..)
  have hc : Continuous fun σ => known π J U σ / cond N U σ :=
    (continuous_known π J U).div (continuous_cond N U) fun σ => (cond_pos N U σ).ne'
  have hi {f : Ω → ℝ} (hf : Continuous f) : Integrable f π.toMeasure :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hg := continuous_gain π N J U
  refine (integral_mono (hi (hg.max continuous_const)) ((hi hg).add (hi hc)) fun σ => ?_).trans ?_
  · change max (gain π N J U σ) 0 ≤ gain π N J U σ + known π J U σ / cond N U σ
    have he : gain π N J U σ = - Real.log (known π J U σ / cond N U σ) := by
      rw [gain,← Real.log_inv,inv_div]
    have hl := Real.log_le_sub_one_of_pos (hr σ)
    exact max_le (le_add_of_nonneg_right (hr σ).le) (by linarith only [he,hl])
  · rw [integral_add' (hi hg) (hi hc),integral_gain hW hN hJ hd hU]
    exact add_le_add le_rfl hp

theorem density_known (V : Finset Site) : DependsOn (density V) (neighborhood V : Set Site) := by
  intro σ τ h
  have hr : read V σ = read V τ := funext fun x => h x.val (subset_neighborhood V x.property)
  have hw := funext (PhaseDiagram.weight_eq_of_neighborhood h betaChi)
  simp only [density,hr,conditionalDensity,hw]

theorem gain_known (hN : neighborhood N ⊆ W) (hJ : J ⊆ W) (hU : U ⊆ N) :
    DependsOn (gain π N J U) (W : Set Site) := by
  intro σ τ h
  have h₁ := density_known N fun x hx => h x (hN hx)
  have h₂ := density_known (N \ U) fun x hx => h x (hN (Ramp.neighbors Finset.sdiff_subset hx))
  have h₃ := actual_known π (J ∪ U) fun x hx => h x ((Finset.mem_union.mp hx).elim (fun hj => hJ hj)
    fun hu => hN (subset_neighborhood N (hU hu)))
  have h₄ := actual_known π J fun x hx => h x (hJ hx)
  simp only [gain,cond,known,h₁,h₂,h₃,h₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
