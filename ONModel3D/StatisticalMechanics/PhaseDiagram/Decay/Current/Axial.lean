module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PointDecay
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing

/-! Monotonicity of the axial two-point function and its comparison with all
other sites by reflection, ward/peak.md, first section. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current

open MeasureTheory ProbabilityTheory
open StatisticalMechanics QuantumFieldTheory.SpinField
open QuantumFieldTheory.SpinField.Critical (spinSignal spinSignal_local)
open QuantumFieldTheory.SpinField.Critical.Cut (crossing crossing_ends mem_crossing mass ratio edgeSum)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState axisReflection)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

theorem signed (h : Threshold.BoundaryState β ν) :
    IsReflectionPositiveState ν.toMeasure ∧ Critical.IsSpinSymmetric ν ∧
      Critical.HasPositiveSpinMoments ν :=
  Threshold.signed_input h.pos h.zero h.stationary h.gibbs

theorem sub_mirror (x : Site) (a : Fin 3) (k : ℤ) :
    x - (Normal.axis a).mirror k x = Pi.single a (2 * x a - k) := by
  rw [Normal.axis_mirror]
  funext b
  by_cases h : b = a
  · subst b
    simp [axisReflection]
    ring
  · simp [axisReflection,h]

/-- Reflect the two sites separately in a plane lying between them. -/
theorem two_sq_le (h : Threshold.BoundaryState β ν)
    (x : Site) (a : Fin 3) {k : ℤ} (hk : 0 ≤ k) (hx : k ≤ 2 * x a) :
    spinTwoPoint ν x ^ 2 ≤
      spinTwoPoint ν (Pi.single a (2 * x a - k)) * spinTwoPoint ν (Pi.single a k) := by
  obtain ⟨hr,hs,_⟩ := signed h
  let n := Normal.axis a
  let c : Fin N := ⟨0,N.pos⟩
  have h0 : Set.MapsTo (n.mirror k) {(0 : Site)} {z | k ≤ n.ht z} := by
    rintro y (rfl : y = 0)
    change k ≤ n.ht (n.mirror k 0)
    rw [n.ht_mirror,map_zero]
    omega
  have h := (n.mirror_positive hr k).covariance_sq_le_of_opposite
    (n.mirror_preserving hr k) (n.mirror_involutive k)
    (Set.finite_singleton x) (Set.singleton_subset_iff.mpr hx)
    (Set.finite_singleton 0) h0 (spinSignal_local ν c x) (spinSignal_local ν c 0)
  change covariance (spinSignal c x) (spinSignal c 0) ν.toMeasure ^ 2 ≤
    covariance (spinSignal c x) (spinSignal c (n.mirror k x)) ν.toMeasure *
    covariance (spinSignal c 0) (spinSignal c (n.mirror k 0)) ν.toMeasure at h
  simp only [hs.covariance_signal hr.stationary,n,sub_mirror] at h
  simp only [sub_zero,Pi.zero_apply,mul_zero,zero_sub,Pi.single_neg,
    spinTwoPoint_neg hr.stationary] at h
  exact h

theorem two_antitone (h : Threshold.BoundaryState β ν) :
    Antitone fun R : ℕ => spinTwoPoint ν (axis R) := by
  obtain ⟨hr,hs,_⟩ := signed h
  let c : Fin N := ⟨0,N.pos⟩
  have h := (Normal.axis 0).pair_antitone hr (k := 0) (Set.finite_singleton (0 : Site))
    (Set.singleton_subset_iff.mpr (show (0 : ℤ) ≤ (Normal.axis 0).ht 0 by simp))
    (spinSignal_local ν c 0)
  intro r s hrs
  have he := h hrs
  simp only [hs.pair_signal hr.stationary,sub_mirror] at he
  simp only [Pi.zero_apply,mul_zero,zero_sub,neg_neg] at he
  exact he

theorem two_single (h : Threshold.BoundaryState β ν) (a : Fin 3) (R : ℕ) :
    spinTwoPoint ν (Pi.single a (R : ℤ)) = spinTwoPoint ν (axis R) := by
  have hc : Critical.HasCubicSymmetry ν := (signed h).1.cubic
  have he : (fun b => (Pi.single a (R : ℤ) : Site) (Equiv.swap 0 a b)) = axis R := by
    funext b
    by_cases h : b = 0
    · simp [h,axis]
    have hb : Equiv.swap 0 a b ≠ a :=
      fun e => h ((Equiv.swap 0 a).injective (e.trans (Equiv.swap_apply_left 0 a).symm))
    rw [Pi.single_eq_of_ne hb,axis,Pi.single_eq_of_ne h]
  have h := hc.twoPoint.1 (Pi.single a (R : ℤ)) a
  rw [he] at h
  exact h.symm

/-- Every site is dominated by the axial site of one of its coordinates. -/
theorem two_le_coord (h : Threshold.BoundaryState β ν) (x : Site) (a : Fin 3) :
    spinTwoPoint ν x ≤ spinTwoPoint ν (axis (x a).natAbs) := by
  have ha (y : Site) (hy : 0 ≤ y a) :
      spinTwoPoint ν y ≤ spinTwoPoint ν (axis (y a).natAbs) := by
    have hh := two_sq_le h y a hy (by omega)
    rw [show 2 * y a - y a = y a by ring,← sq] at hh
    rw [← two_single h a,Int.natCast_natAbs,abs_of_nonneg hy]
    exact le_of_sq_le_sq hh (h.point _).1
  rcases le_total 0 (x a) with hx | hx
  · exact ha x hx
  · have he := ha (-x) (by simpa)
    rwa [spinTwoPoint_neg h.stationary,Pi.neg_apply,Int.natAbs_neg] at he

theorem two_le (h : Threshold.BoundaryState β ν) {x : Site} (a : Fin 3) {R : ℕ}
    (hx : R ≤ (x a).natAbs) : spinTwoPoint ν x ≤ spinTwoPoint ν (axis R) :=
  (two_le_coord h x a).trans (two_antitone h hx)

theorem charge_one (h : Threshold.BoundaryState β ν) (i j : Fin N) (x : Site) :
    charge i j 1 ν x = 2 / (N:ℝ) * spinTwoPoint ν x := by
  obtain ⟨hr,hs,_⟩ := signed h
  have hc (k : Fin N) (y : Site) : Continuous fun σ : SpinConfiguration N => (σ y).val k :=
    (EuclideanSpace.proj k).continuous.comp (continuous_spin N y)
  have hi (k : Fin N) : Integrable
      (fun σ : SpinConfiguration N => (σ 0).val k * (σ x).val k) ν.toMeasure :=
    ((hc k 0).mul (hc k x)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hz (y : Site) : Continuous fun σ : SpinConfiguration N => Critical.Charge.coord i j (σ y) :=
    (Critical.Charge.continuous_coord i j).comp (continuous_apply y)
  have hI : Integrable (fun σ : SpinConfiguration N => Critical.Charge.coord i j (σ 0) ^ 1 *
      (starRingEnd ℂ) (Critical.Charge.coord i j (σ x)) ^ 1) ν.toMeasure :=
    (((hz 0).pow 1).mul ((Complex.continuous_conj.comp (hz x)).pow 1)
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he := Complex.reCLM.integral_comp_comm hI
  unfold charge
  refine he.symm.trans ?_
  have hp (σ : SpinConfiguration N) : Complex.reCLM (Critical.Charge.coord i j (σ 0) ^ 1 *
      (starRingEnd ℂ) (Critical.Charge.coord i j (σ x)) ^ 1) =
      (σ 0).val i * (σ x).val i + (σ 0).val j * (σ x).val j := by
    simp [Critical.Charge.coord,Complex.mul_re]
  simp only [hp]
  rw [integral_add (hi i) (hi j),hs.coordinate_pair hr.stationary,
    hs.coordinate_pair hr.stationary,sub_zero]
  ring

theorem axial_eq (h : Threshold.BoundaryState β ν) (i j : Fin N) (R : ℕ) :
    axial i j ν R = 2 / (N:ℝ) * spinTwoPoint ν (axis R) := charge_one h i j _

theorem axial_nonneg (h : Threshold.BoundaryState β ν) (i j : Fin N) (R : ℕ) :
    0 ≤ axial i j ν R := by
  rw [axial_eq h]
  exact mul_nonneg (by positivity) (h.point _).1

theorem axial_antitone (h : Threshold.BoundaryState β ν) (i j : Fin N) :
    Antitone (axial i j ν) := by
  intro m n hmn
  rw [axial_eq h,axial_eq h]
  exact mul_le_mul_of_nonneg_left (two_antitone h hmn) (by positivity)

/-- Bonds meeting a finite set, three outgoing and three incoming ones at each site. -/
theorem incident_card (S : Finset Site) : (incidentBonds S).card ≤ 6 * S.card := by
  unfold incidentBonds
  refine (Finset.card_union_le _ _).trans ?_
  have hc : (S ×ˢ (Finset.univ : Finset (Fin 3))).card = 3 * S.card := by
    rw [Finset.card_product,Finset.card_univ,Fintype.card_fin,mul_comm]
  have hi := Finset.card_image_le (s := S ×ˢ (Finset.univ : Finset (Fin 3)))
    (f := fun e => (e.1 - Pi.single e.2 1, e.2))
  rw [hc] at hi ⊢
  omega

theorem mem_crossing_box {e : LatticeBond} {R : ℕ} (he : e ∈ crossing (box R)) :
    e ∈ incidentBonds (box (R+1) \ box R) ∧
      (∃ a, R ≤ (e.1 a).natAbs) ∧ ∃ a, R ≤ (target e a).natAbs := by
  have ho {x : Site} (hx : x ∉ box R) : ∃ a, R < (x a).natAbs := by
    by_contra! hh
    exact hx (Fintype.mem_piFinset.mpr fun a => Finset.mem_Icc.mpr (by have := hh a; omega))
  have hs (a : Fin 3) : target e a = e.1 a ∨ target e a = e.1 a + 1 := by
    simp only [target,Pi.add_apply,Pi.single_apply]
    split <;> simp
  obtain ⟨h1,h2⟩ := crossing_ends he
  rw [mem_incident,Finset.mem_sdiff,Finset.mem_sdiff]
  rcases mem_crossing.mp he with ⟨_,hx⟩ | ⟨hx,_⟩
  · obtain ⟨a,ha⟩ := ho hx
    exact ⟨.inr ⟨h2,hx⟩,⟨a,by have := hs a; omega⟩,⟨a,ha.le⟩⟩
  · obtain ⟨a,ha⟩ := ho hx
    exact ⟨.inl ⟨h1,hx⟩,⟨a,ha.le⟩,⟨a,by have := hs a; omega⟩⟩

theorem crossing_box_card {R : ℕ} (hR : 1 ≤ R) :
    ((crossing (box R)).card : ℝ) ≤ 1404 * (R:ℝ) ^ 2 := by
  have hc : ((crossing (box R)).card : ℝ) ≤ 6 * ((box (R+1) \ box R).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card fun _ he => (mem_crossing_box he).1).trans
      (incident_card _)
  have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hs := XY.Current.Packing.boundary_card_le R
  nlinarith only [hc,hs,hr]

/-- The volume of the crossing bonds against a cut ratio of at least one. -/
theorem axial_lower (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (i j : Fin N) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 1 ≤ R → c / (R:ℝ) ^ 2 ≤ axial i j ν R := by
  have hb := h.pos
  have hB : Critical.Cut.Bound β ν := by
    have hi := Threshold.isotropic_bound hN hb
    obtain ⟨ht,hg,_⟩ := isotropicState_spec N β
    rwa [h.unique _ ht hg] at hi
  refine ⟨(2808 * β * Real.exp 2)⁻¹,by positivity,fun R hR => ?_⟩
  have hr : 1 ≤ ratio β ν R := le_of_not_gt fun hr => h.divergent (hB.summable hb.le hr)
  have hm : mass ν R ≤ 1404 * (R:ℝ) ^ 2 * (2 * spinTwoPoint ν (axis R)) := by
    have hs : mass ν R ≤ (crossing (box R)).card • (2 * spinTwoPoint ν (axis R)) := by
      refine Finset.sum_le_card_nsmul _ _ _ fun e he => ?_
      obtain ⟨_,⟨a,ha⟩,b,hb⟩ := mem_crossing_box he
      rw [edgeSum,sub_zero,sub_zero,two_mul]
      exact add_le_add (two_le h a ha) (two_le h b hb)
    rw [nsmul_eq_mul] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right (crossing_box_card hR)
      (mul_nonneg zero_le_two (h.point _).1))
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hh := hr.trans (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * β * Real.exp 2 / (N:ℝ)))
  rw [axial_eq h,div_le_iff₀ (by positivity),inv_le_iff_one_le_mul₀ (by positivity)]
  refine hh.trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current
end
