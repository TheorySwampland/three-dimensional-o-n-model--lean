module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Empirical.Triple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Empirical.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Definition

/-! The relative density of a pair of true-spin blocks, given a
disjoint report, realizes the original conditional mutual information. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Empirical

open StatisticalMechanics MeasureTheory Finset
open StatisticalMechanics.LayerBridge.Surface (InRegion)
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Stress.Fixed.Construction.Displacement.Report.Layer (cmi marginalEntropy)
open NonGaussian (betaChi)

variable {N : ℕ+} {β : ℝ} {Ω Z U V : Finset Site} (ν : ProbabilityMeasure (SpinConfiguration N))

def conditionalDensity (β : ℝ) (h : Disjoint Z U) : C(Pattern N Z × Pattern N U,ℝ) :=
  ⟨fun x => pairDensity ν β h x / windowDensity N Z (β,ν) x.1,
    (pairDensity ν β h).continuous.div
      ((windowDensity N Z (β,ν)).continuous.comp continuous_fst)
      (fun x => (windowDensity_pos β ν x.1).ne')⟩

theorem conditional_positive (h : Disjoint Z U) (x : Pattern N Z × Pattern N U) :
    0 < conditionalDensity ν β h x :=
  div_pos (pair_positive ν h x) (windowDensity_pos β ν x.1)

theorem conditional_mass (hν : InRegion β Ω ν) (hZ : Z ⊆ Ω) (hU : U ⊆ Ω)
    (h : Disjoint Z U) (z : Pattern N Z) :
    (∫ u, conditionalDensity ν β h (z,u) ∂reference N U) = 1 := by
  change (∫ u, pairDensity ν β h (z,u) / windowDensity N Z (β,ν) z ∂reference N U) = 1
  rw [integral_div,pair_marginal_left ν hν hZ hU h,div_self (windowDensity_pos β ν z).ne']

def cornerRatio (β : ℝ) (hZU : Disjoint Z U) (hZV : Disjoint Z V)
    (hV : Disjoint (Z ∪ V) U) : C(Pattern N Z × Pattern N U × Pattern N V,ℝ) :=
  ⟨fun x => tripleDensity ν β hZV hV x * windowDensity N Z (β,ν) x.1 /
      (pairDensity ν β hZU (x.1,x.2.1) * pairDensity ν β hZV (x.1,x.2.2)),
    ((tripleDensity ν β hZV hV).continuous.mul
      ((windowDensity N Z (β,ν)).continuous.comp continuous_fst)).div
      (((pairDensity ν β hZU).continuous.comp (continuous_fst.prodMk continuous_snd.fst)).mul
        ((pairDensity ν β hZV).continuous.comp (continuous_fst.prodMk continuous_snd.snd)))
      (fun x => (mul_pos (pair_positive ν hZU (x.1,x.2.1)) (pair_positive ν hZV (x.1,x.2.2))).ne')⟩

theorem corner_positive (hZU : Disjoint Z U) (hZV : Disjoint Z V) (hV : Disjoint (Z ∪ V) U)
    (x : Pattern N Z × Pattern N U × Pattern N V) : 0 < cornerRatio ν β hZU hZV hV x :=
  div_pos (mul_pos (triple_positive ν hZV hV x) (windowDensity_pos β ν x.1))
    (mul_pos (pair_positive ν hZU _) (pair_positive ν hZV _))

theorem conditional_mul_ratio (hZU : Disjoint Z U) (hZV : Disjoint Z V) (hV : Disjoint (Z ∪ V) U)
    (x : Pattern N Z × Pattern N U × Pattern N V) :
    conditionalDensity ν β hZU (x.1,x.2.1) * cornerRatio ν β hZU hZV hV x =
      tripleDensity ν β hZV hV x / pairDensity ν β hZV (x.1,x.2.2) := by
  dsimp only [conditionalDensity,cornerRatio,ContinuousMap.coe_mk]
  field_simp [(windowDensity_pos β ν x.1).ne',(pair_positive ν hZU (x.1,x.2.1)).ne',
    (pair_positive ν hZV (x.1,x.2.2)).ne']

theorem ratio_column (hν : InRegion β Ω ν) (hZ : Z ⊆ Ω) (hU : U ⊆ Ω) (hV : V ⊆ Ω)
    (hZU : Disjoint Z U) (hZV : Disjoint Z V) (hV' : Disjoint (Z ∪ V) U)
    (z : Pattern N Z) (v : Pattern N V) :
    (∫ u, conditionalDensity ν β hZU (z,u) * cornerRatio ν β hZU hZV hV' (z,u,v)
      ∂reference N U) = 1 := by
  have he (u : Pattern N U) := conditional_mul_ratio ν (β := β) hZU hZV hV' (z,u,v)
  simp_rw [he]
  rw [integral_div,triple_marginal ν hν hZ hU hV hZV hV',div_self (pair_positive ν hZV (z,v)).ne']

theorem weight_mul_ratio (hZU : Disjoint Z U) (hZV : Disjoint Z V) (hV : Disjoint (Z ∪ V) U)
    (x : Pattern N Z × Pattern N U × Pattern N V) :
    weight (windowDensity N Z (β,ν)) (conditionalDensity ν β hZU) (conditionalDensity ν β hZV) x *
      cornerRatio ν β hZU hZV hV x = tripleDensity ν β hZV hV x := by
  dsimp only [weight]
  calc
    _ = (windowDensity N Z (β,ν) x.1 * conditionalDensity ν β hZV (x.1,x.2.2)) *
        (conditionalDensity ν β hZU (x.1,x.2.1) * cornerRatio ν β hZU hZV hV x) := by ring
    _ = _ := by
      rw [conditional_mul_ratio]
      dsimp only [conditionalDensity,ContinuousMap.coe_mk]
      field_simp [(windowDensity_pos β ν x.1).ne',(pair_positive ν hZV (x.1,x.2.2)).ne']

private theorem ratio_log (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hZU : Disjoint Z U) (hZV : Disjoint Z V) (hV : Disjoint (Z ∪ V) U) (σ : SpinConfiguration 2) :
    Real.log (cornerRatio ν betaChi hZU hZV hV (read Z σ,read U σ,read V σ)) =
      Real.log (windowDensity 2 (Z ∪ V ∪ U) (betaChi,ν) (read (Z ∪ V ∪ U) σ)) +
        Real.log (windowDensity 2 Z (betaChi,ν) (read Z σ)) -
        (Real.log (windowDensity 2 (Z ∪ U) (betaChi,ν) (read (Z ∪ U) σ)) +
          Real.log (windowDensity 2 (Z ∪ V) (betaChi,ν) (read (Z ∪ V) σ))) := by
  let x := (read Z σ,read U σ,read V σ)
  have ht := (triple_positive ν (β := betaChi) hZV hV x).ne'
  have hz := (windowDensity_pos betaChi ν (read Z σ)).ne'
  have hu := (pair_positive ν (β := betaChi) hZU (read Z σ,read U σ)).ne'
  have hv := (pair_positive ν (β := betaChi) hZV (read Z σ,read V σ)).ne'
  change Real.log (tripleDensity ν betaChi hZV hV x * windowDensity 2 Z (betaChi,ν) x.1 /
    (pairDensity ν betaChi hZU (x.1,x.2.1) * pairDensity ν betaChi hZV (x.1,x.2.2))) = _
  rw [Real.log_div (mul_ne_zero ht hz) (mul_ne_zero hu hv),Real.log_mul ht hz,Real.log_mul hu hv]
  have h₁ : pairDensity ν betaChi hZU (read Z σ,read U σ) =
      windowDensity 2 (Z ∪ U) (betaChi,ν) (read (Z ∪ U) σ) := by
    change windowDensity 2 _ _ (join hZU (read Z σ,read U σ)) = _
    rw [join_read]
  have h₂ : pairDensity ν betaChi hZV (read Z σ,read V σ) =
      windowDensity 2 (Z ∪ V) (betaChi,ν) (read (Z ∪ V) σ) := by
    change windowDensity 2 _ _ (join hZV (read Z σ,read V σ)) = _
    rw [join_read]
  have h₃ : tripleDensity ν betaChi hZV hV x =
      windowDensity 2 (Z ∪ V ∪ U) (betaChi,ν) (read (Z ∪ V ∪ U) σ) := by
    change windowDensity 2 _ _ (join hV (join hZV (read Z σ,read V σ),read U σ)) = _
    rw [join_read,join_read]
  change Real.log (tripleDensity ν betaChi hZV hV x) +
    Real.log (windowDensity 2 Z (betaChi,ν) (read Z σ)) -
    (Real.log (pairDensity ν betaChi hZU (read Z σ,read U σ)) +
      Real.log (pairDensity ν betaChi hZV (read Z σ,read V σ))) = _
  rw [h₁,h₂,h₃]

theorem entropy_eq_cmi (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hν : InRegion betaChi Ω ν) (hZ : Z ⊆ Ω) (hU : U ⊆ Ω) (hV : V ⊆ Ω)
    (hZU : Disjoint Z U) (hZV : Disjoint Z V) (hV' : Disjoint (Z ∪ V) U) :
    conditionalEntropy (reference 2 Z) (reference 2 U) (reference 2 V)
      (windowDensity 2 Z (betaChi,ν)) (conditionalDensity ν betaChi hZU)
      (conditionalDensity ν betaChi hZV) (cornerRatio ν betaChi hZU hZV hV') = cmi ν Z U V := by
  let K := cornerRatio ν betaChi hZU hZV hV'
  have hK : Continuous fun x => Real.log (K x) :=
    K.continuous.log (fun x => (corner_positive ν hZU hZV hV' x).ne')
  unfold conditionalEntropy
  simp_rw [← mul_assoc,weight_mul_ratio,mul_comm _ (Real.log _)]
  rw [← triple_integral ν hν hZ hU hV hZV hV' hK.measurable]
  change (∫ σ, Real.log (cornerRatio ν betaChi hZU hZV hV' (read Z σ,read U σ,read V σ))
    ∂ν.toMeasure) = _
  simp_rw [ratio_log ν hZU hZV hV']
  let L (T : Finset Site) (σ : SpinConfiguration 2) :=
    Real.log (windowDensity 2 T (betaChi,ν) (read T σ))
  have hL (T : Finset Site) : Integrable (L T) ν.toMeasure :=
    (((windowDensity 2 T (betaChi,ν)).continuous.comp (continuous_read T)).log
      (fun σ => (windowDensity_pos betaChi ν (read T σ)).ne')).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  change (∫ σ, L (Z ∪ V ∪ U) σ + L Z σ - (L (Z ∪ U) σ + L (Z ∪ V) σ) ∂ν.toMeasure) = _
  have he := integral_sub ((hL (Z ∪ V ∪ U)).add (hL Z)) ((hL (Z ∪ U)).add (hL (Z ∪ V)))
  simp only [Pi.add_apply] at he
  rw [he,integral_add (hL (Z ∪ V ∪ U)) (hL Z),integral_add (hL (Z ∪ U)) (hL (Z ∪ V))]
  unfold cmi marginalEntropy
  rw [union_right_comm Z U V]
  change _ = -(∫ σ, L (Z ∪ U) σ ∂ν.toMeasure) + -(∫ σ, L (Z ∪ V) σ ∂ν.toMeasure) -
    -(∫ σ, L (Z ∪ V ∪ U) σ ∂ν.toMeasure) - -(∫ σ, L Z σ ∂ν.toMeasure)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Empirical
end
