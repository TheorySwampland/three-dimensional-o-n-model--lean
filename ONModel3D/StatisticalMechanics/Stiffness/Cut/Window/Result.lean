module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Window.Probe

/-! The scaled Ward field of a smooth test with compact support strictly to the
left of the plane `x 0 = 0` is a window: it has bounded energy, moves little under
macroscopic translations, and reads single bonds with total weight `R^(3/2)`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut

open Filter MeasureTheory QFTInfra.Foundation
open Joint (Test Compact jointField sampleNorm bondPoint)
open PhaseDiagram (LatticeBond)
open QuantumFieldTheory.SpinField.OrderedPhase (Scale samplePoint sampleConstant
  sampleConstant_pos)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {v y : SpinSpace N} {w : Test}

theorem IsProbe.mono {S S' : Set Site} {c c' : ℝ} {F : SpinConfiguration N → ℝ}
    (h : IsProbe S c F) (hS : S ⊆ S') (hc : c ≤ c') : IsProbe S' c' F := by
  obtain ⟨I, b, f, h1, h2, h3⟩ := h
  exact ⟨I, b, f, fun e he => ⟨(h1 e he).1, (h1 e he).2.1, (h1 e he).2.2.1,
    hS (h1 e he).2.2.2.1, hS (h1 e he).2.2.2.2⟩, h2, h3.trans hc⟩

namespace Window

/-- The support lies at a positive distance from the plane. -/
theorem exists_margin (hc : Compact w) (hs : ∀ a, tsupport (w a) ⊆ {z | z 0 < 0}) :
    ∃ c : ℝ, 0 < c ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ a z, w a z ≠ 0 → z 0 ≤ -c ∧ ‖z‖ ≤ ρ := by
  let K : Set (Point 2) := ⋃ a, tsupport (w a)
  have hK : IsCompact K := isCompact_iUnion fun a => hc a
  have hm {a z} (h : w a z ≠ 0) : z ∈ K := Set.mem_iUnion.mpr ⟨a, subset_tsupport _ h⟩
  obtain ⟨ρ, hρ⟩ := hK.isBounded.exists_norm_le
  rcases K.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, 0, le_rfl, fun a z h => ?_⟩
    exact ((he ▸ hm h : z ∈ (∅ : Set (Point 2)))).elim
  · obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hne (continuous_apply (0 : Fin 3)).continuousOn
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hz₀
    refine ⟨-(z₀ 0), neg_pos.mpr (hs a ha), max ρ 0, le_max_right _ _, fun a z h => ⟨?_, ?_⟩⟩
    · rw [neg_neg]
      exact hmax (hm h)
    · exact (hρ z (hm h)).trans (le_max_left _ _)

/-- Both sites of an active bond lie within one lattice step of a point of the support. -/
theorem active_near {r : Scale} {e : LatticeBond} (h : IsActive r w e) :
    ∃ a z, w a z ≠ 0 ∧ ∀ s : Site, s = e.1 ∨ s = target e → ∀ j, |(s j : ℝ) - r.val * z j| ≤ 1 := by
  have hr : (0:ℝ) < r.val := r.property
  have hd (j : Fin 3) : ((Pi.single e.2 1 : Site) j : ℝ) ∈ Set.Icc (0:ℝ) 1 := by
    by_cases hj : j = e.2
    · subst hj
      simp
    · simp [Pi.single_eq_of_ne hj]
  have hp (j : Fin 3) : r.val * samplePoint r e.1 j = e.1 j := mul_div_cancel₀ _ hr.ne'
  rcases h with h | ⟨-, h⟩
  · refine ⟨_, _, h, fun s hs j => ?_⟩
    have hb : r.val * bondPoint r e.2 e.1 j = e.1 j + ((Pi.single e.2 1 : Site) j : ℝ) / 2 := by
      change r.val * (samplePoint r e.1 j + (2 * r.val)⁻¹ * (Pi.single e.2 1 : Point 2) j) = _
      have h1 : (Pi.single e.2 1 : Point 2) j = ((Pi.single e.2 1 : Site) j : ℝ) := by
        by_cases hj : j = e.2
        · subst hj
          simp
        · simp [Pi.single_eq_of_ne hj]
      rw [mul_add, hp, h1]
      field_simp
    rw [hb]
    rcases hs with rfl | rfl
    · rw [abs_le]
      constructor <;> linarith only [(hd j).1, (hd j).2]
    · change |((e.1 j + (Pi.single e.2 1 : Site) j : ℤ) : ℝ) - _| ≤ 1
      push_cast
      rw [abs_le]
      constructor <;> linarith only [(hd j).1, (hd j).2]
  · refine ⟨_, _, h, fun s hs j => ?_⟩
    rw [hp]
    rcases hs with rfl | rfl
    · rw [sub_self, abs_zero]
      exact zero_le_one
    · change |((e.1 j + (Pi.single e.2 1 : Site) j : ℤ) : ℝ) - _| ≤ 1
      push_cast
      rw [add_sub_cancel_left, abs_of_nonneg (hd j).1]
      exact (hd j).2

theorem sum_flow_le {r : Scale} (hr : 1 ≤ r.val) (w : Test) (I : Finset LatticeBond) :
    ∑ e ∈ I, |flow r w e| ≤
      17 * sampleConstant * (∑ i, sampleNorm (w (some i))) * r.val ^ (3/2 : ℝ) := by
  classical
  have hr' : (0:ℝ) < r.val := r.property
  have hs : I ⊆ I.image Prod.fst ×ˢ Finset.univ := fun e he =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ he, Finset.mem_univ _⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => abs_nonneg _).trans ?_
  rw [Finset.sum_product_right, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := (Joint.sum_abs_sample_le hr (Joint.bondTest r i (w (some i))) (I.image Prod.fst)).trans
    (mul_le_mul_of_nonneg_left (Joint.sampleNorm_bondTest_le hr i (w (some i)))
      (mul_nonneg sampleConstant_pos.le (pow_nonneg hr'.le 3)))
  have h2 (x : Site) : |flow r w (x, i)| =
      r.val ^ (-(3:ℝ)/2) * |Joint.bondTest r i (w (some i)) (samplePoint r x)| := by
    rw [flow, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr'.le _), Joint.bondTest_sample]
  simp only [h2, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hr'.le _)).trans_eq ?_
  have h3 : r.val ^ (-(3:ℝ)/2) * r.val ^ 3 = r.val ^ (3/2 : ℝ) := by
    rw [← Real.rpow_natCast r.val 3, ← Real.rpow_add hr']
    norm_num
  rw [← h3]
  ring

theorem sum_mass_le {r : Scale} (hr : 1 ≤ r.val) (w : Test) (I : Finset LatticeBond) :
    ∑ e ∈ I, |mass r w e| ≤ sampleConstant * sampleNorm (w none) * r.val ^ (3/2 : ℝ) := by
  classical
  have hr' : (0:ℝ) < r.val := r.property
  have hs : I ⊆ I.image Prod.fst ×ˢ Finset.univ := fun e he =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ he, Finset.mem_univ _⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => abs_nonneg _).trans ?_
  have h2 (x : Site) : ∑ i : Fin 3, |mass r w (x, i)| =
      r.val ^ (-(5:ℝ)/2) * |w none (samplePoint r x)| := by
    rw [Finset.sum_eq_single 0 (fun i _ hi => by simp [mass, hi]) (by simp)]
    simp only [mass, ite_true, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr'.le _)]
  rw [Finset.sum_product]
  simp only [h2, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (Joint.sum_abs_sample_le hr (w none) _)
    (Real.rpow_nonneg hr'.le _)).trans ?_
  have h3 : r.val ^ (-(5:ℝ)/2) * r.val ^ 3 = r.val ^ (1/2 : ℝ) := by
    rw [← Real.rpow_natCast r.val 3, ← Real.rpow_add hr']
    norm_num
  have h4 : r.val ^ (1/2 : ℝ) ≤ r.val ^ (3/2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  calc _ = sampleConstant * sampleNorm (w none) * r.val ^ (1/2 : ℝ) := by rw [← h3]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4
      (mul_nonneg sampleConstant_pos.le (apply_nonneg _ _))

theorem isProbe_jointField (hc : Compact w) (hs : ∀ a, tsupport (w a) ⊆ {z | z 0 < 0}) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ᶠ R : ℕ in atTop,
      IsProbe {x | (x 0 : ℝ) ≤ -(c * R) ∧ ∀ i, |(x i : ℝ)| ≤ C * R} (C * (R:ℝ) ^ (3/2 : ℝ))
        (jointField (N := N) β T v y (natScale R) w) := by
  obtain ⟨c, hc0, ρ, hρ, hw⟩ := exists_margin hc hs
  let A := 17 * sampleConstant * (∑ i, sampleNorm (w (some i))) * (|β| * ‖T‖) +
    sampleConstant * sampleNorm (w none) * (‖y‖ * (1 + ‖v‖))
  refine ⟨c/2, by positivity, max (ρ + 1) A, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈2/c⌉₊] with R hR hRc
  have hr1 := one_le_natScale R
  have hv := natScale_val hR
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hcR : 1 ≤ c/2 * R := by
    have := (Nat.le_ceil (2/c)).trans (Nat.cast_le.mpr hRc)
    rw [div_le_iff₀ hc0] at this
    linarith only [this]
  let r := natScale R
  refine IsProbe.mono (S := {x | (x 0 : ℝ) ≤ -(c/2 * R) ∧ ∀ i, |(x i : ℝ)| ≤ (ρ + 1) * R})
    (c := A * (R:ℝ) ^ (3/2 : ℝ)) ⟨activeBonds hc r, load β T v y r w,
      fun e σ => term β T v y r w e σ / load β T v y r w e, fun e he => ?_, fun σ => ?_, ?_⟩
    (fun x hx => ⟨hx.1, fun i => (hx.2 i).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg R))⟩)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg R) _))
  · obtain ⟨a, z, hz, hn⟩ := active_near (mem_activeBonds.mp he)
    obtain ⟨hz0, hzn⟩ := hw a z hz
    rw [show r.val = R from hv] at hn
    have hm (s : Site) (h : s = e.1 ∨ s = target e) :
        (s 0 : ℝ) ≤ -(c/2 * R) ∧ ∀ i, |(s i : ℝ)| ≤ (ρ + 1) * R := by
      refine ⟨?_, fun i => ?_⟩
      · have h1 := (abs_le.mp (hn s h 0)).2
        have h2 := mul_le_mul_of_nonneg_left hz0 (Nat.cast_nonneg (α := ℝ) R)
        linarith only [h1, h2, hcR]
      · have h1 : |(s i : ℝ)| ≤ |(s i : ℝ) - R * z i| + |R * z i| := by
          have := abs_add_le ((s i : ℝ) - R * z i) (R * z i)
          rwa [sub_add_cancel] at this
        have h2 : |R * z i| ≤ R * ρ := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) R)]
          exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm z i).trans hzn) (Nat.cast_nonneg R)
        linarith only [h1, h2, hn s h i, hR1]
    refine ⟨(continuous_term r w e).div_const _, fun σ τ h => ?_, fun σ => ?_,
      hm _ (.inl rfl), hm _ (.inr rfl)⟩
    · exact congrArg (· / _) (depends_term r w e h)
    · rw [abs_div, abs_of_nonneg (load_nonneg r w e)]
      exact div_le_one_of_le₀ (abs_term_le r w e σ) (load_nonneg r w e)
  · refine (jointField_eq_sum hc r σ).trans (Finset.sum_congr rfl fun e _ => ?_)
    refine (mul_div_cancel_of_imp' fun h0 => ?_).symm
    exact abs_nonpos_iff.mp ((abs_term_le r w e σ).trans_eq h0)
  · simp only [abs_of_nonneg (load_nonneg r w _)]
    simp only [load, Finset.sum_add_distrib, ← Finset.sum_mul]
    have h1 := mul_le_mul_of_nonneg_right (sum_flow_le hr1 w (activeBonds hc r))
      (mul_nonneg (abs_nonneg β) (norm_nonneg T))
    have h2 := mul_le_mul_of_nonneg_right (sum_mass_le hr1 w (activeBonds hc r))
      (show 0 ≤ ‖y‖ * (1 + ‖v‖) by positivity)
    rw [hv] at h1 h2
    refine (add_le_add h1 h2).trans_eq ?_
    simp only [A]
    ring

end Window

/-- The Ward field of a test on the left side is a window. -/
theorem isWindow_jointField (hβ : 0 < β) (h : IsPhase β ν) (hT : T.adjoint = -T) (y : SpinSpace N)
    (hc : Compact w) (hs : ∀ a, tsupport (w a) ⊆ {z | z 0 < 0}) :
    IsWindow ν fun R => jointField β T (magnetization ν) y (natScale R) w where
  probe := Window.isProbe_jointField hc hs
  energy := (Window.jointField_energy hβ h hT y hc).imp fun _ H => .of_forall H
  modulus := (Window.jointField_modulus hβ h hT y hc).imp fun _ H =>
    (eventually_ge_atTop 1).mono H

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut
end
