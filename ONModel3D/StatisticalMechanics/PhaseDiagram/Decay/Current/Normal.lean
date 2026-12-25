module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Ward
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Flow

/-! The bonds of the two seams of the slab against the pair of sources:
ward/peak.md (3) and (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current

open MeasureTheory ProbabilityTheory Filter
open QuantumFieldTheory.SpinField
open QuantumFieldTheory.SpinField.Critical.Cut (crossing)
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

theorem four_bound (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    Critical.Cut.FourBound ν i j := by
  obtain ⟨ht,hg,_⟩ := isotropicState_spec N β
  have hu := (uniqueIsotropic_of_two_le hN h.pos).tendsto_torus (l := atTop)
    (p := dyadicProjection) (tendsto_const_nhds (x := β)) eventually_injOn_dyadic
  rw [h.unique _ ht hg] at hu
  exact Critical.Cut.fourBound_of_tendsto hu ((Critical.dyadicPairBound hij _ h.pos).mono
    fun k hk => Critical.Cut.fourBound_of_period hij h.pos.le hk)

/-- Two pairs of sources at mutual distance at least `T`, ward/peak.md (3). -/
theorem source_square (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    {a b x y : Site} {T : ℕ}
    (h1 : spinTwoPoint ν (x-a) ≤ spinTwoPoint ν (axis T))
    (h2 : spinTwoPoint ν (y-a) ≤ spinTwoPoint ν (axis T))
    (h3 : spinTwoPoint ν (x-b) ≤ spinTwoPoint ν (axis T))
    (h4 : spinTwoPoint ν (y-b) ≤ spinTwoPoint ν (axis T)) :
    ∫ σ, Critical.Cut.cross i j a b σ * Critical.Cut.cross i j x y σ ∂ν.toMeasure ≤
      Real.exp 2 * axial i j ν T ^ 2 := by
  obtain ⟨_,hs,hp⟩ := signed h
  have hf := four_bound hN h hij x y a b
  have hi (u v : Site) : Integrable (fun σ => Critical.Cut.cross i j a b σ *
      Critical.Cut.cross i j u v σ) ν.toMeasure :=
    integrable_of_continuous ((Critical.Cut.continuous_cross i j _ _).mul
      (Critical.Cut.continuous_cross i j _ _))
  rw [Critical.Cut.integral_fourCharge hs hij,Critical.Cut.integral_sumCross,
    Critical.Cut.integral_cross_sum_swap hs i j x y a b] at hf
  simp only [Critical.Cut.sumCross,mul_add,integral_add (hi x y) (hi y x)] at hf
  have hn := Critical.Cut.integral_cross_nonneg hp i j y x a b
  have hg := (h.point (axis T)).1
  have hm := mul_le_mul (add_le_add h1 h2) (add_le_add h3 h4)
    (add_nonneg (h.point _).1 (h.point _).1) (add_nonneg hg hg)
  have hm' := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4 * Real.exp 2)
  have hN' : (0:ℝ) < N := by positivity
  have hnn := mul_nonneg (sq_nonneg (N:ℝ)) hn
  rw [axial_eq h,mul_pow,div_pow]
  rw [show Real.exp 2 * (2 ^ 2 / (N:ℝ) ^ 2 * spinTwoPoint ν (axis T) ^ 2) =
    (4 * Real.exp 2 * spinTwoPoint ν (axis T) ^ 2) / (N:ℝ) ^ 2 by ring,le_div_iff₀ (by positivity)]
  nlinarith only [hf,hm',hnn]

theorem cross_local (ν : ProbabilityMeasure (SpinConfiguration N)) (i j : Fin N) (a b : Site) :
    IsLocalL2 ν.toMeasure {a, b} (Critical.Cut.cross i j a b) := by
  have hc := Critical.Cut.continuous_cross i j a b
  refine ⟨hc.measurable,hc.memLp_of_hasCompactSupport (.of_compactSpace _),fun σ τ h => ?_⟩
  simp only [Critical.Cut.cross,h a (by simp),h b (by simp)]

/-- Reflection in the plane `2 * x 0 = p` between the bond and the sources. -/
theorem split (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {a b x : Site} {p : ℤ}
    (hab : (2 * a 0 ≤ p ∧ 2 * b 0 ≤ p ∧ p ≤ 2 * x 0) ∨
      (p ≤ 2 * a 0 ∧ p ≤ 2 * b 0 ∧ 2 * x 0 + 2 ≤ p)) :
    (∫ σ, Critical.Cut.cross i j a b σ * edge i j x σ ∂ν.toMeasure) ^ 2 ≤
      flow i j ν (2 * x 0 + 1 - p).natAbs *
        ∫ σ, Critical.Cut.cross i j a b σ * Critical.Cut.cross i j
          ((Normal.axis 0).mirror p a) ((Normal.axis 0).mirror p b) σ ∂ν.toMeasure := by
  obtain ⟨hr,_,_⟩ := signed h
  let n := Normal.axis 0
  have hx := Critical.Cut.continuous_cross i j a b
  have hm := cross_mean h hij a b
  have hc : covariance (Critical.Cut.cross i j a b)
      (fun σ => Critical.Cut.cross i j a b (σ ∘ n.mirror p)) ν.toMeasure =
      ∫ σ, Critical.Cut.cross i j a b σ * Critical.Cut.cross i j (n.mirror p a) (n.mirror p b) σ
        ∂ν.toMeasure :=
    covariance_mean hx (Critical.Cut.continuous_cross i j (n.mirror p a) (n.mirror p b)) hm
  rw [← hc,← edge_square h hij,← covariance_mean hx (continuous_edge i j x) hm]
  have hh (y : Site) : p ≤ n.ht (n.mirror p y) ↔ 2 * y 0 ≤ p := by
    rw [n.ht_mirror]
    change p ≤ 2 * p - 2 * y 0 ↔ _
    omega
  rcases hab with ⟨ha,hb,hp⟩ | ⟨ha,hb,hp⟩
  · rw [covariance_comm]
    refine (n.mirror_positive hr p).covariance_sq_le_of_opposite
      (n.mirror_preserving hr p) (n.mirror_involutive p) (Set.toFinite _) ?_ (Set.toFinite _) ?_
      (edge_local ν i j x) (cross_local ν i j a b)
    · rintro y (rfl | rfl)
      · exact hp
      · change p ≤ 2 * (x + Pi.single 0 1 : Site) 0
        simp only [Pi.add_apply,Pi.single_eq_same]
        omega
    · rintro y (rfl | rfl)
      · exact (hh _).mpr ha
      · exact (hh _).mpr hb
  · rw [mul_comm]
    refine (n.mirror_positive hr p).covariance_sq_le_of_opposite
      (n.mirror_preserving hr p) (n.mirror_involutive p) (Set.toFinite _) ?_ (Set.toFinite _) ?_
      (cross_local ν i j a b) (edge_local ν i j x)
    · rintro y (rfl | rfl)
      · exact ha
      · exact hb
    · rintro y (rfl | rfl)
      · exact (hh _).mpr (by omega)
      · refine (hh _).mpr ?_
        simp only [Pi.add_apply,Pi.single_eq_same]
        omega

/-- A plane at distance `T` from the bond and from the sources separates them. -/
theorem reading_le (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    {T D k : ℕ} {e : LatticeBond} {p : ℤ} (he : e.2 = 0) (hT : 1 ≤ T)
    (hp : (2 * (k:ℤ) ≤ p ∧ p ≤ 2 * e.1 0) ∨ (p ≤ 2 * (k:ℤ) ∧ 2 * e.1 0 + 2 ≤ p))
    (h1 : T ≤ (2 * e.1 0 + 1 - p).natAbs) (h2 : T ≤ (2 * (k:ℤ) - p).natAbs) :
    |reading i j ν D e k| ≤ Real.exp 1 * Real.sqrt (flow i j ν T) * axial i j ν T := by
  have ha : axis k 0 = (k:ℤ) := by simp [axis]
  have hm (x : Site) : (Normal.axis 0).mirror p x 0 = p - x 0 := by
    rw [Normal.axis_mirror]
    simp [QFTInfra.LatticeMaximalCorrelation.axisReflection]
  have hs := split h hij (a := axis k) (b := far D k) (x := e.1) (p := p)
    (by rw [ha,far_zero]; omega)
  have hr : reading i j ν D e k = ∫ σ, Critical.Cut.cross i j (axis k) (far D k) σ *
      edge i j e.1 σ ∂ν.toMeasure := by
    simp only [reading,target,he,edge]
  have hq := source_square hN h hij (a := axis k) (b := far D k)
    (x := (Normal.axis 0).mirror p (axis k)) (y := (Normal.axis 0).mirror p (far D k)) (T := T)
    (two_le h 0 (by rw [Pi.sub_apply,hm,ha]; omega))
    (two_le h 0 (by rw [Pi.sub_apply,hm,ha,far_zero]; omega))
    (two_le h 0 (by rw [Pi.sub_apply,hm,ha,far_zero]; omega))
    (two_le h 0 (by rw [Pi.sub_apply,hm,far_zero]; omega))
  have hf := flow_antitone h hij hT h1
  have hf0 := flow_nonneg h hij hT
  have hg := axial_nonneg h i j T
  rw [hr]
  apply abs_le_of_sq_le_sq _ (by positivity)
  refine hs.trans ((mul_le_mul_of_nonneg_left hq (flow_nonneg h hij (hT.trans h1))).trans
    ((mul_le_mul_of_nonneg_right hf (by positivity)).trans_eq ?_))
  rw [mul_pow,mul_pow,Real.sq_sqrt hf0,← Real.exp_natCast_mul]
  push_cast
  rw [mul_one]
  ring

/-- Every seam bond is at distance `T` from the sources, on the slab's
own height and outside of twice its width, ward/peak.md (5). -/
theorem normal (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ T D k : ℕ, 1 ≤ T → T ≤ D → (k = 0 ∨ 7 * T ≤ k) →
      ∀ e ∈ crossing (slab T D), e.2 = 0 →
        |reading i j ν D e k| ≤ C * Real.sqrt (flow i j ν T) * axial i j ν T := by
  refine ⟨Real.exp 1,Real.exp_pos _,fun T D k hT _ hk e he h0 => ?_⟩
  have hl := (crossing_height he h0).1
  rcases hk with rfl | hk
  · rcases hl with hl | hl
    · exact reading_le hN h hij (p := 4 * T) h0 hT (by omega) (by omega) (by omega)
    · exact reading_le hN h hij (p := -(4 * T)) h0 hT (by omega) (by omega) (by omega)
  · rcases hl with hl | hl
    · exact reading_le hN h hij (p := 10 * T) h0 hT (by omega) (by omega) (by omega)
    · exact reading_le hN h hij (p := 4 * T) h0 hT (by omega) (by omega) (by omega)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current
end
