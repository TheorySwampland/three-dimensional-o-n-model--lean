module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Axial

/-! The exact flux through the slab against a pair of sources of the same
height: ward/peak.md (4) for a sharp slab and one product of the sources. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current

open MeasureTheory Infrared
open QuantumFieldTheory.SpinField
open QuantumFieldTheory.SpinField.Critical.Cut (crossing speed generator mem_crossing)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {S : Finset Site} {T D k : ℕ}

theorem mem_slab {x : Site} : x ∈ slab T D ↔
    (-(3 * T : ℤ) ≤ x 0 ∧ x 0 ≤ 3 * T) ∧ (-(D : ℤ) ≤ x 1 ∧ x 1 ≤ D) ∧
      (-(D : ℤ) ≤ x 2 ∧ x 2 ≤ D) := by
  simp [slab,Fintype.mem_piFinset,Fin.forall_fin_succ]

theorem far_zero : far D k 0 = k := by simp [far,axis]

theorem far_one : far D k 1 = 4 * D := by simp [far,axis]

/-- Sources outside the rotated set see no flux. -/
theorem balance (hg : IsGibbsState β ν) (i j : Fin N) {a b : Site} (ha : a ∉ S) (hb : b ∉ S) :
    0 = β * ∑ e ∈ crossing S, difference (speed S) e *
      ∫ σ, Critical.Cut.cross i j a b σ * Critical.Cut.current i j e.1 (target e) σ
        ∂ν.toMeasure := by
  have hd (t : ℝ) (σ : SpinConfiguration N) : HasDerivAt
      (fun r => Critical.Cut.cross i j a b (Infrared.flow (generator i j) (speed S) r σ)) 0 t := by
    have hu (x : Site) (hx : x ∉ S) (c : Fin N) :=
      (EuclideanSpace.proj (𝕜 := ℝ) c).hasFDerivAt.comp_hasDerivAt
        t (hasDerivAt_flow (generator i j) (speed S) t σ x)
    refine ((hu a ha i).mul (hu b hb j)).congr_deriv ?_
    simp only [Critical.Cut.speed_apply,ite_eq_right ha,ite_eq_right hb,
      zero_smul,map_zero,mul_zero,zero_mul,add_zero]
  have hw := gibbs_variation hg (generator i j) (speed S)
    (Critical.Cut.continuous_cross i j a b) (continuous_const (y := (0:ℝ))) hd
  rw [integral_zero] at hw
  rw [hw]
  congr 1
  let X (e : LatticeBond) (σ : SpinConfiguration N) := difference (speed S) e *
    (Critical.Cut.cross i j a b σ * Critical.Cut.current i j e.1 (target e) σ)
  have hi (e : LatticeBond) : Integrable (X e) ν.toMeasure :=
    (((Critical.Cut.continuous_cross i j a b).mul
      (Critical.Cut.continuous_current i j e.1 (target e))).const_mul _
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (σ) : Critical.Cut.cross i j a b σ * score (generator i j) (speed S) σ =
      ∑ e ∈ crossing S, X e σ := by
    rw [score,Critical.Cut.speed_support,Finset.mul_sum,crossing,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    rw [Critical.Cut.generator_current]
    by_cases hd : difference (speed S) e = 0
    · simp [hd]
    · rw [ite_eq_left hd]
      unfold X
      ring
  simp only [he]
  rw [integral_finsetSum _ (fun e _ => hi e)]
  simp only [X,integral_const_mul]

theorem ward_zero (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hD : 1 ≤ D) :
    spinTwoPoint ν (axis (4 * D)) / (N:ℝ) =
      β * ∑ e ∈ crossing (slab T D), difference (speed (slab T D)) e * reading i j ν D e 0 := by
  have ha : axis 0 ∈ slab T D := by simp [mem_slab,axis]
  have hb : far D 0 ∉ slab T D := by
    rw [mem_slab,far_one]
    intro hh
    have := hh.2.1
    omega
  have hw := Critical.Cut.ward h.stationary h.gibbs (signed h).2.1 hij ha hb
  rw [show far D 0 - axis 0 = Pi.single 1 ((4 * D : ℕ) : ℤ) by simp [far],two_single h] at hw
  exact hw

theorem ward_far (h : Threshold.BoundaryState β ν) (i j : Fin N) (hk : 3 * T < k) :
    0 = β * ∑ e ∈ crossing (slab T D), difference (speed (slab T D)) e * reading i j ν D e k := by
  apply balance h.gibbs
  · rw [mem_slab]
    intro hh
    have := hh.1
    simp only [axis,Pi.single_eq_same] at this
    omega
  · rw [mem_slab,far_zero]
    intro hh
    have := hh.1
    omega

theorem slab_card : (slab T D).card = (6 * T + 1) * (2 * D + 1) ^ 2 := by
  rw [slab,Fintype.card_piFinset,Fin.prod_univ_three]
  simp only [Fin.isValue,ite_true,one_ne_zero,ite_false,show (2 : Fin 3) ≠ 0 by decide,Int.card_Icc]
  rw [show ((3 * T : ℤ) + 1 - -(3 * T)).toNat = 6 * T + 1 by omega,
    show ((D : ℤ) + 1 - -D).toNat = 2 * D + 1 by omega]
  ring

/-- A crossing bond along the first axis lies over the square, at one of two heights. -/
theorem crossing_height {e : LatticeBond} (he : e ∈ crossing (slab T D)) (h0 : e.2 = 0) :
    (e.1 0 = 3 * T ∨ e.1 0 = -(3 * T) - 1) ∧ (-(D : ℤ) ≤ e.1 1 ∧ e.1 1 ≤ D) ∧
      (-(D : ℤ) ≤ e.1 2 ∧ e.1 2 ≤ D) := by
  have ht : target e 0 = e.1 0 + 1 ∧ target e 1 = e.1 1 ∧ target e 2 = e.1 2 := by
    simp [target,h0]
  rw [mem_crossing,mem_slab,mem_slab,ht.1,ht.2.1,ht.2.2] at he
  omega

theorem normal_card (T D : ℕ) :
    ((crossing (slab T D)).filter fun e => e.2 = 0).card ≤ 2 * (2 * D + 1) ^ 2 := by
  let I := Finset.Icc (-(D : ℤ)) D
  let F : LatticeBond → ℤ × ℤ × ℤ := fun e => (e.1 0,e.1 1,e.1 2)
  have hI : I.card = 2 * D + 1 := by
    rw [Int.card_Icc]
    omega
  have hle : ((crossing (slab T D)).filter fun e => e.2 = 0).card ≤
      (({(3 * T : ℤ), -(3 * T : ℤ) - 1} : Finset ℤ) ×ˢ I ×ˢ I).card := by
    apply Finset.card_le_card_of_injOn F
    · intro e he
      obtain ⟨he,h0⟩ := Finset.mem_filter.mp he
      have hh := crossing_height he h0
      simp only [F,I,Finset.coe_product,Set.mem_prod,Finset.mem_coe,Finset.mem_insert,
        Finset.mem_singleton,Finset.mem_Icc]
      exact hh
    · intro e he f hf hef
      have h1 := (Finset.mem_filter.mp he).2
      have h2 := (Finset.mem_filter.mp hf).2
      obtain ⟨h3,h4⟩ := Prod.mk.inj hef
      obtain ⟨h4,h5⟩ := Prod.mk.inj h4
      refine Prod.ext (funext fun a => ?_) (h1.trans h2.symm)
      fin_cases a <;> assumption
  refine hle.trans ?_
  rw [Finset.card_product,Finset.card_product,hI,← sq]
  exact Nat.mul_le_mul_right _ Finset.card_le_two

theorem crossing_card : ∃ C : ℝ, 0 < C ∧ ∀ T D : ℕ, 1 ≤ T → T ≤ D →
    ((crossing (slab T D)).card : ℝ) ≤ C * (D:ℝ) ^ 3 ∧
    (((crossing (slab T D)).filter fun e => e.2 = 0).card : ℝ) ≤ C * (D:ℝ) ^ 2 := by
  refine ⟨378,by norm_num,fun T D hT hD => ?_⟩
  have h1 : (crossing (slab T D)).card ≤ 378 * D ^ 3 := by
    refine (Finset.card_filter_le _ _).trans ((incident_card _).trans ?_)
    rw [slab_card]
    calc
      _ ≤ 6 * ((7 * D) * (3 * D) ^ 2) := by gcongr <;> omega
      _ = _ := by ring
  have h2 : ((crossing (slab T D)).filter fun e => e.2 = 0).card ≤ 378 * D ^ 2 := by
    refine (normal_card T D).trans ?_
    calc
      _ ≤ 2 * (3 * D) ^ 2 := by gcongr; omega
      _ ≤ _ := by rw [mul_pow]; omega
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current
end
