module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Positive.Point

/-! The three-point function converges to the product of two Newton kernels relative to
the coefficient, at points with different coordinates. The contraction of the two ordinary
labels with each other vanishes, because the three-point function stays bounded there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open Tensor (point corner norm_corner_le)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_sub)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem corner_zero (R : ℕ) : corner R 0 = 0 := by
  funext a
  simp [corner]

theorem norm_point_radius {R : ℕ} (hR : 0 < R) (x : Site) : ‖point R x‖ * R ≤ 2 * radius x := by
  have h := norm_point_sub hR x 0
  have h1 : point R 0 = 0 := by
    ext a
    simp [Tensor.point_apply]
  rw [h1,sub_zero] at h
  have h2 := radius_sub x 0
  rw [sub_zero] at h2
  rwa [h2]

/-- The mass of a sampled well is of the order of its scale. -/
theorem well_mass : ∃ K : ℝ, 0 < K ∧ ∀ (ε : ℝ) (v : Space) (L : ℕ), 0 < ε →
    ∀ᶠ R : ℕ in atTop, ∑ x ∈ box (L * R), |well ε (point R x - v)| / (R:ℝ)^3 ≤ K * ε := by
  obtain ⟨K,hK,hw⟩ := exists_well_bound
  let V := volume.real (closedBall (0 : Space) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨K * (8 * V) + 1,by positivity,fun ε v L hε => ?_⟩
  have hev : ∀ᶠ R : ℕ in atTop, 4 / ε ≤ (R:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hev,eventually_ge_atTop 1] with R h1 hR
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  let f : Site → ℝ := fun x => if x ∈ box (L * R) then |well ε (point R x - v)| / (R:ℝ)^3 else 0
  have h2 : ∑ x ∈ box (L * R), |well ε (point R x - v)| / (R:ℝ)^3 = ∑ x ∈ box (L * R), f x :=
    Finset.sum_congr rfl fun x hx => by simp only [f,ite_eq_left hx]
  rw [h2,Tensor.sum_eq_integral hR fun z hz => by simp only [f,ite_eq_right hz]]
  have h3 (x : Space) : ‖f (corner R x)‖ ≤
      (closedBall v (2 * ε)).indicator (fun _ => K / ε ^ 2 / (R:ℝ)^3) x := by
    simp only [f]
    split_ifs with h
    · by_cases hx : x ∈ closedBall v (2 * ε)
      · rw [indicator_of_mem hx,Real.norm_of_nonneg (by positivity)]
        gcongr
        exact hw ε hε _
      · have h4 : well ε (point R (corner R x) - v) = 0 := by
          refine well_eq_zero hε (.inr ?_)
          rw [mem_closedBall,dist_eq_norm,not_le] at hx
          have h5 := norm_corner_le hR x
          have h6 : 2 / (R:ℝ) ≤ ε / 2 := by
            rw [div_le_iff₀ hR']
            rw [div_le_iff₀ hε] at h1
            linarith
          have h7 := norm_sub_le (x - v) (x - point R (corner R x))
          rw [sub_sub_sub_cancel_left,norm_sub_rev x] at h7
          have h8 : point R (corner R x) - v = x - v - (x - point R (corner R x)) := by abel
          rw [h8]
          have h9 := norm_sub_norm_le (x - v) (x - point R (corner R x))
          rw [norm_sub_rev x (point R (corner R x))] at h9
          linarith
        rw [h4,abs_zero,zero_div,norm_zero]
        exact indicator_nonneg (fun _ _ => by positivity) _
    · rw [norm_zero]
      exact indicator_nonneg (fun _ _ => by positivity) _
  have h4 : ∫ x, f (corner R x) ≤ K / ε ^ 2 / (R:ℝ)^3 * ((2 * ε) ^ 3 * V) := by
    refine (le_abs_self _).trans ((norm_integral_le_of_norm_le
      ((continuous_const.continuousOn.integrableOn_compact
        (isCompact_closedBall v (2 * ε))).integrable_indicator measurableSet_closedBall)
        (.of_forall h3)).trans_eq ?_)
    rw [integral_indicator_const _ measurableSet_closedBall,smul_eq_mul,mul_comm]
    congr 1
    rw [Measure.real,Measure.addHaar_closedBall' _ _ (by positivity)]
    simp [V,Measure.real,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 * ε) ^ 3)]
  calc (R:ℝ)^3 * ∫ x, f (corner R x) ≤ (R:ℝ)^3 * (K / ε ^ 2 / (R:ℝ)^3 * ((2 * ε) ^ 3 * V)) := by
        gcongr
    _ = K * (8 * V) * ε := by
        field_simp
        ring
    _ ≤ _ := by nlinarith

/-- The contraction of the two ordinary labels is of the order of the scale. -/
theorem contraction_small (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hr : Regular i j ν)
    {v : Space} (hv : v ≠ 0) : ∃ K : ℝ, 0 < K ∧ ∀ (ε : ℝ) (L : ℕ), 0 < ε → 4 * ε ≤ ‖v‖ →
      ∀ᶠ R : ℕ in atTop,
        |read i j ν [.well true L ε v,.spot true v,.pole false 0] R| ≤ K * ε := by
  obtain ⟨K,hK,hm⟩ := well_mass
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let a := min (‖v‖ / 4) 1
  have ha : 0 < a := by positivity
  obtain ⟨M,hM,hb⟩ := triple_bound h hij hr ha (min_le_right _ _)
  refine ⟨K * M,by positivity,fun ε L hε h4 => ?_⟩
  have hev : ∀ᶠ R : ℕ in atTop, 4 / ‖v‖ ≤ (R:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hm ε v L hε,hb,hev,eventually_ge_atTop 1] with R h1 h2 h3 hR
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hrad {x : Site} (hx : ‖v‖ / 2 ≤ ‖point R x‖) : a * R ≤ radius x := by
    have h5 := norm_point_radius hR x
    have h6 : a ≤ ‖v‖ / 4 := min_le_left _ _
    nlinarith
  have hcv : a * R ≤ radius (corner R v) := hrad (by
    have h5 := norm_corner_le hR v
    have h6 : 2 / (R:ℝ) ≤ ‖v‖ / 2 := by
      rw [div_le_iff₀ hR']
      rw [div_le_iff₀ hv0] at h3
      linarith
    have h7 := norm_sub_norm_le v (point R (corner R v))
    rw [norm_sub_rev] at h7
    linarith)
  rw [Piece.well,read_wave_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h5 (x : Site) (hx : x ∈ box (L * R)) : |well ε (point R x - v) / (R:ℝ)^3 *
      mean i j ν R (.site true x :: [Piece.spot true v,.pole false 0].map (Piece.atom R))| ≤
        |well ε (point R x - v)| / (R:ℝ)^3 * M := by
    have h6 : [Piece.spot true v,.pole false 0].map (Piece.atom R) =
        [.site true (corner R v),.pole false 0] := by
      simp [Piece.atom,Atom.site,corner_zero]
    rw [h6,abs_mul,abs_div,abs_of_pos (pow_pos hR' 3)]
    by_cases h7 : well ε (point R x - v) = 0
    · simp [h7]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_of_nonneg (mean_triple_nonneg h hij _ _ _ _)]
    refine h2 _ _ (hrad ?_) hcv
    have h8 : ‖point R x - v‖ ≤ 3 / 2 * ε := by
      by_contra h9
      exact h7 (well_eq_zero hε (.inr (not_le.mp h9)))
    have h9 := norm_sub_norm_le v (point R x)
    rw [norm_sub_rev] at h9
    linarith
  refine (Finset.sum_le_sum h5).trans ?_
  rw [← Finset.sum_mul]
  nlinarith

/-- Both ordinary labels taken at the double label, at small scales. -/
theorem coefficient_scale (hn : Null i j ν) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16) {L : ℕ}
    (hL : 1 ≤ L) : Tendsto (fun R => read i j ν
      [.well true L (4 * δ) 0,.well true L δ 0,.pole false 0] R - 2 * coefficient i j ν R)
        atTop (𝓝 0) := by
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hn0 : ‖(0 : Space)‖ = 0 := norm_zero
  have hpole (ε ε' : ℝ) (hε : 0 < ε) : Disjoint {x : Space | ε ≤ ‖x - 0‖ ∧ ‖x - 0‖ ≤ 3 / 2 * ε'}
      (Piece.pole false 0).region := disjoint_left.mpr fun x hx hx' => by
    have h4 := hx.1
    rw [show x = 0 from hx',sub_self,norm_zero] at h4
    linarith
  have hclear (ε : ℝ) (hε : 0 < ε) (h : ε ≤ 1 / 4) : Clear [Piece.well true L ε 0,.pole false 0] :=
    Kind.clear (p := 0) hε (by rw [hn0]; linarith) (.residue true false)
  -- the outer window first, then the inner one
  have h1 := well_change (s := true) hn (hclear δ hδ (by linarith)) (p := 0) (ε := 4 * δ)
    (ε' := 1 / 4) (L := L) (by positivity) (by linarith) (by rw [hn0]; linarith) (fun a ha => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · refine disjoint_left.mpr fun x hx hx' => ?_
        have h3 := (well_region hδ 0 hx').2
        have h4 := hx.1
        linarith
      · exact hpole _ _ (by positivity))
  have h2 := well_change (s := true) hn (hclear (1 / 4) (by norm_num) le_rfl) (p := 0) (ε := δ)
    (ε' := 1 / 16) (L := L) hδ hδ' (by rw [hn0]; linarith) (fun a ha => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · refine disjoint_left.mpr fun x hx hx' => ?_
        have h3 := (well_region (by norm_num : (0:ℝ) < 1 / 4) 0 hx').1
        have h4 := hx.2
        linarith
      · exact hpole _ _ hδ)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hbox (ε : ℝ) (hε : 0 < ε) (h : ε ≤ 1 / 4) (M : ℕ) (hM : 1 ≤ M) :
      tsupport (fun x => well ε (x - 0)) ⊆ ball 0 M :=
    (well_regular (s := true) hε (by
      have : (1:ℝ) ≤ M := by exact_mod_cast hM
      rw [hn0]; linarith)).2.2
  have h4 : 2 * coefficient i j ν R =
      read i j ν [.well true L (1/16) 0,.well true L (1/4) 0,.pole false 0] R := by
    rw [coefficient,mul_div_cancel₀ _ two_ne_zero]
    simp only [Piece.well]
    rw [read_wave_box hR (hbox (1/16) (by norm_num) (by norm_num) 1 le_rfl)
      (hbox (1/16) (by norm_num) (by norm_num) L hL) true,
      read_perm (List.Perm.swap _ _ _),
      read_wave_box hR (hbox (1/4) (by norm_num) le_rfl 1 le_rfl)
      (hbox (1/4) (by norm_num) le_rfl L hL) true,read_perm (List.Perm.swap _ _ _)]
  rw [h4,read_perm (V := [.well true L (1/4) 0,.well true L δ 0,.pole false 0])
    (List.Perm.swap _ _ _)]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
