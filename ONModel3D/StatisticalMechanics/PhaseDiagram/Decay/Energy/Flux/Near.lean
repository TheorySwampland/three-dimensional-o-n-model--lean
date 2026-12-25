module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Flux.Observe
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.State

/-! The near prices of the two parts of an observable and of the planar spin,
reconnect/prefix.md (4), (5). The even part costs at most the six reflected
squares of the observable, the spin the inverse of the distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open MeasureTheory ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 IsReflectionPositiveState Normal)
open QuantumFieldTheory.SpinField
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection
open Radial (rad)
open Ratio (IsLocal evenPart turn echo sixfold)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}
  {U V : SpinConfiguration N → ℂ} {r D : ℕ}

/-- The reflected square splits into the two real parts. -/
theorem echo_split (hs : Critical.IsSpinSymmetric ν) (hij : i ≠ j) (hV : IsLocal i j V r) (n : Normal) (k : ℤ) :
    echo ν V n k = n.reflectedCov ν.toMeasure k (part V 0) +
      n.reflectedCov ν.toMeasure k (part V 1) := by
  have h1 (c : Fin 2) : n.reflectedCov ν.toMeasure k (part V c) =
      ∫ σ, part V c σ * part V c (σ ∘ n.mirror k) ∂ν.toMeasure := by
    have hc := part_continuous hV.continuous c
    have hm : Continuous fun σ : SpinConfiguration N => part V c (σ ∘ n.mirror k) :=
      hc.comp (continuous_pi fun x => continuous_apply (n.mirror k x))
    change covariance (part V c) (fun σ => part V c (σ ∘ n.mirror k)) ν.toMeasure = _
    rw [covariance_eq_sub (hc.memLp_of_hasCompactSupport (.of_compactSpace _))
      (hm.memLp_of_hasCompactSupport (.of_compactSpace _)),part_mean hs hij hV,zero_mul,sub_zero]
    rfl
  rw [h1,h1,echo,complex_split ν hV.continuous (complex_continuous hV.continuous n k)]
  rfl

/-- The box lies on one side of each plane at a larger distance. -/
theorem box_side (hD : r ≤ D) (k : Fin 3) :
    ((box r : Set Site) ⊆ {x | (Normal.axis k).ht x ≤ 2*(D:ℤ)}) ∧
      (box r : Set Site) ⊆ {x | -(2*(D:ℤ)) ≤ (Normal.axis k).ht x} := by
  have hb (x : Site) (hx : x ∈ (box r : Set Site)) : -(D:ℤ) ≤ x k ∧ x k ≤ D := by
    have h1 := Finset.mem_coe.mp hx
    simp only [box,Fintype.mem_piFinset,Finset.mem_Icc] at h1
    have := h1 k
    omega
  constructor <;> intro x hx <;> have := hb x hx
  · change 2 * x k ≤ 2 * (D:ℤ)
    omega
  · change -(2*(D:ℤ)) ≤ 2 * x k
    omega

theorem echo_nonneg (hr : IsReflectionPositiveState ν.toMeasure) (hV : IsLocal i j V r)
    (hD : r ≤ D) (k : Fin 3) :
    0 ≤ echo ν V (.axis k) (2*D) ∧ 0 ≤ echo ν V (.axis k) (-(2*D)) :=
  ⟨complex_nonneg hr _ (box r).finite_toSet (.inl (box_side hD k).1) hV.continuous hV.locality,
    complex_nonneg hr _ (box r).finite_toSet (.inr (box_side hD k).2) hV.continuous hV.locality⟩

/-- The real parts of an observable are priced by its two reflected squares. -/
theorem part_priced (hs : Critical.IsSpinSymmetric ν) (hr : IsReflectionPositiveState ν.toMeasure)
    (hij : i ≠ j) (hV : IsLocal i j V r) (hD : r ≤ D) {P : ℝ}
    (hP : ∀ k, echo ν V (.axis k) (2*D) ≤ P ∧ echo ν V (.axis k) (-(2*D)) ≤ P) (c : Fin 2) :
    Priced ν.toMeasure (2*D) P (part V c) := by
  have hl (c : Fin 2) := part_box (ν := ν) hV c
  have hpos (c : Fin 2) (k : Fin 3) :
      0 ≤ (Normal.axis k).reflectedCov ν.toMeasure (2*(D:ℤ)) (part V c) ∧
        0 ≤ (Normal.axis k).reflectedCov ν.toMeasure (-(2*(D:ℤ))) (part V c) := by
    have hc := part_continuous hV.continuous c
    have he (z : ℤ) : (Normal.axis k).reflectedCov ν.toMeasure z (part V c) =
        ∫ σ, (((part V c σ : ℝ) : ℂ) *
          conj ((part V c (σ ∘ (Normal.axis k).mirror z) : ℝ) : ℂ)).re ∂ν.toMeasure := by
      have hm : Continuous fun σ : SpinConfiguration N => part V c (σ ∘ (Normal.axis k).mirror z) :=
        hc.comp (continuous_pi fun x => continuous_apply ((Normal.axis k).mirror z x))
      change covariance (part V c) (fun σ => part V c (σ ∘ (Normal.axis k).mirror z)) _ = _
      rw [covariance_eq_sub (hc.memLp_of_hasCompactSupport (.of_compactSpace _))
        (hm.memLp_of_hasCompactSupport (.of_compactSpace _)),part_mean hs hij hV,zero_mul,sub_zero]
      refine integral_congr_ae (.of_forall fun σ => ?_)
      simp [Complex.mul_re]
    have hF : Continuous fun σ => ((part V c σ : ℝ) : ℂ) := Complex.continuous_ofReal.comp hc
    have hFl : ∀ σ τ, Set.EqOn σ τ (box r : Set Site) →
        ((part V c σ : ℝ) : ℂ) = ((part V c τ : ℝ) : ℂ) := fun σ τ h => by
      rw [(hl c).dependsOn h]
    rw [he,he]
    exact ⟨complex_nonneg hr _ (box r).finite_toSet (.inl (box_side hD k).1) hF hFl,
      complex_nonneg hr _ (box r).finite_toSet (.inr (box_side hD k).2) hF hFl⟩
  intro k
  push_cast
  have h1 := (hP k).1
  have h2 := (hP k).2
  rw [echo_split hs hij hV] at h1 h2
  have h3 := hpos 0 k
  have h4 := hpos 1 k
  fin_cases c
  · exact ⟨(le_add_of_nonneg_right h4.1).trans h1,(le_add_of_nonneg_right h4.2).trans h2⟩
  · exact ⟨(le_add_of_nonneg_left h3.1).trans h1,(le_add_of_nonneg_left h3.2).trans h2⟩

/-- The even part is priced by the six planes. -/
theorem even_priced (hs : Critical.IsSpinSymmetric ν) (hr : IsReflectionPositiveState ν.toMeasure)
    (hij : i ≠ j) (hU : IsLocal i j U r) (hD : r ≤ D) (hD0 : 0 < D) (c : Fin 2) :
    Priced ν.toMeasure (2*D) (sixfold ν U D / D) (part (evenPart U) c) := by
  have hD1 : (D:ℝ) ≠ 0 := by exact_mod_cast hD0.ne'
  have hsix : sixfold ν U D / D =
      ∑ k : Fin 3, (echo ν U (.axis k) (2*D) + echo ν U (.axis k) (-(2*D))) := by
    rw [sixfold,mul_div_cancel_left₀ _ hD1]
  have hturn : IsLocal i j (fun σ => U (σ ∘ turn)) r :=
    { continuous := hU.continuous.comp turn_continuous
      locality := fun σ τ h => hU.locality (σ ∘ turn) (τ ∘ turn) fun x hx => h (turn_box hx)
      charge := fun h s σ => hU.charge h s (σ ∘ turn) }
  have hdiff : Continuous fun σ => (U σ - U (σ ∘ turn)) / 2 :=
    (hU.continuous.sub hturn.continuous).div_const 2
  have hdl : ∀ σ τ, Set.EqOn σ τ (box r : Set Site) →
      (U σ - U (σ ∘ turn)) / 2 = (U τ - U (τ ∘ turn)) / 2 := fun σ τ h => by
    rw [hU.locality σ τ h,hturn.locality σ τ h]
  have hint (f : SpinConfiguration N → ℝ) (hf : Continuous f) : Integrable f ν.toMeasure :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hc (F : SpinConfiguration N → ℂ) (hF : Continuous F) (n : Normal) (z : ℤ) :
      Integrable (fun σ => (F σ * conj (F (σ ∘ n.mirror z))).re) ν.toMeasure :=
    hint _ (Complex.continuous_re.comp (hF.mul (Complex.continuous_conj.comp
      (complex_continuous hF n z))))
  have hpar (n : Normal) (z : ℤ) : echo ν (evenPart U) n z +
      (∫ σ, ((U σ - U (σ ∘ turn)) / 2 *
        conj ((U (σ ∘ n.mirror z) - U ((σ ∘ n.mirror z) ∘ turn)) / 2)).re ∂ν.toMeasure) =
      (echo ν U n z + echo ν (fun σ => U (σ ∘ turn)) n z) / 2 := by
    rw [echo,echo,echo,← integral_add (hc _ (even_local hU).continuous n z) (hc _ hdiff n z),
      ← integral_add (hc _ hU.continuous n z) (hc _ hturn.continuous n z),← integral_div]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [evenPart,map_div₀,map_add,map_sub,Complex.conj_ofNat,Complex.mul_re,Complex.div_ofNat_re,
      Complex.div_ofNat_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
    ring
  have hrefl (k : Fin 3) (z : ℤ) : echo ν (fun σ => U (σ ∘ turn)) (.axis k) z =
      echo ν U (.axis k) (if k = 0 then -z else z) := by
    have hm := turn_preserving hr
    have h2 := integral_map hm.aemeasurable (μ := ν.toMeasure)
      (Complex.continuous_re.comp (hU.continuous.mul (Complex.continuous_conj.comp
        (complex_continuous hU.continuous (.axis k) (if k = 0 then -z else z))))).aestronglyMeasurable
    rw [hm.map_eq] at h2
    rw [echo,echo]
    refine Eq.trans (integral_congr_ae (.of_forall fun σ => ?_)) h2.symm
    have h3 : (σ ∘ (Normal.axis k).mirror z) ∘ turn =
        (σ ∘ turn) ∘ (Normal.axis k).mirror (if k = 0 then -z else z) := by
      funext x
      change σ _ = σ _
      congr 1
      rw [Normal.axis_mirror,Normal.axis_mirror]
      funext l
      by_cases h : k = 0
      · subst h
        by_cases hl : l = 0
        · subst hl; simp [turn,QFTInfra.LatticeMaximalCorrelation.axisReflection]; ring
        · simp [turn,QFTInfra.LatticeMaximalCorrelation.axisReflection,hl]
      · by_cases hl : l = 0
        · subst hl; simp [turn,QFTInfra.LatticeMaximalCorrelation.axisReflection,h,Ne.symm h]
        · by_cases hk : l = k
          · subst hk; simp [turn,QFTInfra.LatticeMaximalCorrelation.axisReflection,h]
          · simp [turn,QFTInfra.LatticeMaximalCorrelation.axisReflection,h,hl,hk]
    change (U (σ ∘ turn) * conj (U ((σ ∘ (Normal.axis k).mirror z) ∘ turn))).re = _
    rw [h3]
    rfl
  have hpos (k : Fin 3) := echo_nonneg hr hU hD k
  have hle (k : Fin 3) : echo ν U (.axis k) (2*D) + echo ν U (.axis k) (-(2*D)) ≤
      sixfold ν U D / D := by
    rw [hsix]
    exact Finset.single_le_sum (f := fun k : Fin 3 => echo ν U (.axis k) (2*D) +
      echo ν U (.axis k) (-(2*D))) (fun k _ => add_nonneg (hpos k).1 (hpos k).2) (Finset.mem_univ k)
  refine part_priced hs hr hij (even_local hU) hD (fun k => ?_) c
  have h1 := complex_nonneg hr (.axis k) (box r).finite_toSet (.inl (box_side hD k).1) hdiff hdl
  have h2 := complex_nonneg hr (.axis k) (box r).finite_toSet (.inr (box_side hD k).2) hdiff hdl
  have h3 := hpar (.axis k) (2*D)
  have h4 := hpar (.axis k) (-(2*D))
  rw [hrefl] at h3 h4
  have h5 := hle k
  have h6 := hpos k
  by_cases h : k = 0
  · simp only [h,ite_true,neg_neg] at h1 h2 h3 h4 h5 h6 ⊢
    constructor <;> linarith
  · simp only [h,ite_false] at h3 h4
    constructor <;> linarith

/-- The planar spin costs the inverse distance. -/
theorem spin_priced (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hD : 0 < D) (c : Fin 2) :
    Priced ν.toMeasure (2*D) (750 / (2*D : ℕ)) (part (spin i j) c) := by
  obtain ⟨hr,hs,_⟩ := Current.signed h
  refine part_priced hs hr hij (spin_local 0) (Nat.zero_le D) (fun k => ?_) c
  have he (z : ℤ) : echo ν (spin i j) (.axis k) z = charge i j 1 ν (Pi.single k z) := by
    rw [charge_cross hs hij,← mean_cross hs hij (spin_local 0) (spin_local 0)]
    rw [echo]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    have h1 : (Normal.axis k).mirror z 0 = Pi.single k z := by
      rw [Normal.axis_mirror]
      funext l
      by_cases hl : l = k
      · subst hl; simp [QFTInfra.LatticeMaximalCorrelation.axisReflection]
      · simp [QFTInfra.LatticeMaximalCorrelation.axisReflection,hl]
    simp [spin,QFTInfra.LatticeMaximalCorrelation.translate,h1]
  have hN : (1:ℝ) ≤ N := by exact_mod_cast N.pos
  have hb (z : ℤ) (hz : z.natAbs = 2*D) : charge i j 1 ν (Pi.single k z) ≤ 750 / (2*D : ℕ) := by
    have hrad : rad (Pi.single k z : Site) = 2*D := by
      rw [← hz]
      apply le_antisymm
      · refine Finset.sup_le fun l _ => ?_
        by_cases hl : l = k
        · subst hl; simp
        · simp [hl]
      · refine (le_of_eq ?_).trans (le_rad _ k)
        simp
    have h1 := (base h i j).dominated (x := Pi.single k z) (by omega)
    rw [hrad] at h1
    refine (le_abs_self _).trans (h1.trans ((infrared h i j (t := 2*D) (by omega)).trans ?_))
    have h2 : (750:ℝ) / N ≤ 750 := div_le_self (by norm_num) hN
    gcongr
  rw [he,he]
  exact ⟨hb _ (by omega),hb _ (by omega)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
