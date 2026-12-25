module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Side

/-! The three-point function with both ordinary ends behind the double label at a
record, discovery/front.md (2), and records at fixed multiples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

open MeasureTheory
open Growth
open Tensor (shell)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)
open Threshold (BoundaryState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {ρ : ℝ}

theorem cover_sum {ι : Type*} [Fintype ι] {S : Finset Site} {C : ι → Finset Site}
    (hS : ∀ u ∈ S, ∃ a, u ∈ C a) {f : Site → ℝ} (hf : ∀ u, 0 ≤ f u) :
    ∑ u ∈ S, f u ≤ ∑ a, ∑ u ∈ C a, f u := by
  classical
  calc ∑ u ∈ S, f u ≤ ∑ u ∈ S, ∑ a, if u ∈ C a then f u else 0 := by
        refine Finset.sum_le_sum fun u hu => ?_
        obtain ⟨a, ha⟩ := hS u hu
        have h1 := Finset.single_le_sum (f := fun a => if u ∈ C a then f u else 0)
          (fun a _ => by split_ifs; exacts [hf u, le_rfl]) (Finset.mem_univ a)
        simpa only [ha, ite_true] using h1
    _ = ∑ a, ∑ u ∈ S, if u ∈ C a then f u else 0 := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun a _ => by
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => (Finset.mem_filter.mp hu).2)
        fun _ _ _ => hf _

/-- A fixed multiple of a record is a record with another constant. -/
theorem record_multiple (h : BoundaryState β ν) (hij : i ≠ j) (hρ : 0 ≤ ρ) (C₀ : ℝ) {M : ℕ}
    (hM : 1 ≤ M) : ∃ (C : ℝ) (R₀ : ℕ), 1 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
      IsRecord (double i j ν) ρ C₀ R → IsRecord (double i j ν) ρ C (M * R) := by
  have p := profile h hij
  obtain ⟨K, R₀, hK, hR₀, hcomp⟩ := record_comparable h hij hρ C₀ M
  refine ⟨(|C₀| + 1) * K, R₀, hR₀, fun R hR hrec l hl hlR => ?_⟩
  have hb := (hcomp R hR hrec (M * R) ((Nat.le_mul_of_pos_left _ hM).trans
    (Nat.le_mul_of_pos_left _ hM)) le_rfl).2.2.2
  have hl₀ : (0:ℝ) < l := by exact_mod_cast hl
  have hR₁ : (0:ℝ) < R := by exact_mod_cast hR₀.trans hR
  have hRM : (R:ℝ) ≤ (M * R : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_left _ hM
  have hbR := p.double_pos R
  have hbM := p.double_pos (M * R)
  have hX : 0 ≤ (((M * R : ℕ) : ℝ) / l) ^ ρ := by positivity
  rcases le_total l R with h1 | h1
  · have h2 : ((R:ℝ) / l) ^ ρ ≤ (((M * R : ℕ) : ℝ) / l) ^ ρ :=
      Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hRM hl₀.le) hρ
    calc _ ≤ C₀ * ((R:ℝ) / l) ^ ρ * double i j ν R := hrec l hl h1
      _ ≤ |C₀| * ((R:ℝ) / l) ^ ρ * double i j ν R := by gcongr; exact le_abs_self _
      _ ≤ (|C₀| + 1) * (((M * R : ℕ) : ℝ) / l) ^ ρ * (K * double i j ν (M * R)) := by
        gcongr
        linarith
      _ = _ := by ring
  · have h2 : 1 ≤ (((M * R : ℕ) : ℝ) / l) ^ ρ :=
      Real.one_le_rpow ((one_le_div hl₀).mpr (by exact_mod_cast hlR)) hρ
    calc _ ≤ double i j ν R := p.double_anti h1
      _ ≤ 1 * 1 * (K * double i j ν (M * R)) := by rwa [one_mul, one_mul]
      _ ≤ (|C₀| + 1) * (((M * R : ℕ) : ℝ) / l) ^ ρ * (K * double i j ν (M * R)) := by
        gcongr
        linarith [abs_nonneg C₀]
      _ = _ := by ring

theorem cap_card (c : ℝ) (L : ℕ) {R : ℕ} (hR : 1 ≤ R) (k : Fin 3) (s : ℤˣ) :
    ((cap c L R k s).card : ℝ) ≤ (2 * L + 1) ^ 3 * R ^ 3 := by
  have h4 : (cap c L R k s).card ≤ (2 * (L * R) + 1) ^ 3 :=
    (Finset.card_filter_le _ _).trans_eq (Product.card_box _)
  have h5 : (2 * (L * R) + 1 : ℝ) ≤ (2 * L + 1) * R := by
    have : (1:ℝ) ≤ R := by exact_mod_cast hR
    linarith
  calc ((cap c L R k s).card : ℝ) ≤ (2 * (L * R) + 1 : ℝ) ^ 3 := by exact_mod_cast h4
    _ ≤ ((2 * L + 1) * R) ^ 3 := pow_le_pow_left₀ (by positivity) h5 3
    _ = _ := by ring

theorem cap_radius {c : ℝ} {L R : ℕ} {k : Fin 3} {s : ℤˣ} {u : Site} (hu : u ∈ cap c L R k s) :
    c * R ≤ radius u := by
  have h5 : ((s : ℤ) * u k : ℤ) ≤ (radius u : ℤ) := by
    have := coord_le u k
    rcases unit_sign s with h6 | h6 <;> rw [h6] <;> omega
  exact (mem_cap.mp hu).2.trans (by exact_mod_cast h5)

/-- One application of the triangle inequality through a common part of two sets. -/
theorem pairs_through (h : BoundaryState β ν) (hij : i ≠ j) {U V D : Finset Site}
    {A B M G P Q : ℝ} (hU : ∀ u ∈ U, charge i j 1 ν u ≤ A) (hV : ∀ v ∈ V, charge i j 1 ν v ≤ A)
    (hU' : (U.card : ℝ) ≤ B) (hV' : (V.card : ℝ) ≤ B) (hM : 0 < M)
    (hD : M ≤ ∑ d ∈ D, charge i j 1 ν d) (hA : 0 ≤ A) (hB : 0 ≤ B) (hG : 2 * A * B ≤ G * M)
    (hP : pairs i j ν U D ≤ P) (hQ : pairs i j ν V D ≤ Q) : pairs i j ν U V ≤ G * (P + Q) := by
  have p := profile h hij
  have h4 := triangle_sum h hij U V D hU hV
  have hq₁ := pairs_nonneg p U D
  have hq₂ := pairs_nonneg p V D
  have h8 := mul_le_mul hV' hP hq₁ hB
  have h9 := mul_le_mul hU' hQ hq₂ hB
  refine le_of_mul_le_mul_right ?_ hM
  calc _ ≤ _ := mul_le_mul_of_nonneg_left hD (pairs_nonneg p U V)
    _ ≤ _ := h4
    _ ≤ 2 * A * (B * P + B * Q) := mul_le_mul_of_nonneg_left (add_le_add h8 h9) (by positivity)
    _ = 2 * A * B * (P + Q) := by ring
    _ ≤ G * M * (P + Q) := mul_le_mul_of_nonneg_right hG (add_nonneg (hq₁.trans hP) (hq₂.trans hQ))
    _ = _ := by ring

/-- Two caps in any position carry at most a multiple of one cap. -/
theorem caps_compare (h : BoundaryState β ν) (hij : i ≠ j) {c : ℝ} {L R : ℕ} {A B M G : ℝ}
    (hend : ∀ k s, ∀ u ∈ cap c L R k s, charge i j 1 ν u ≤ A)
    (hcard : ∀ k s, ((cap c L R k s).card : ℝ) ≤ B) (hM : 0 < M)
    (hmass : ∀ (k l : Fin 3) (s t : ℤˣ), k ≠ l →
      M ≤ ∑ d ∈ cap c L R k s ∩ cap c L R l t, charge i j 1 ν d)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hG₀ : 0 ≤ G) (hG : 2 * A * B ≤ G * M) (k l : Fin 3) (s t r : ℤˣ) :
    pairs i j ν (cap c L R k s) (cap c L R l t) ≤
      (2 * G + G * (1 + 2 * G)) * pairs i j ν (cap c L R 0 r) (cap c L R 0 r) := by
  have p := profile h hij
  generalize hO : pairs i j ν (cap c L R 0 r) (cap c L R 0 r) = O
  have hO₀ : 0 ≤ O := hO ▸ pairs_nonneg p _ _
  have hself (k : Fin 3) (s : ℤˣ) : pairs i j ν (cap c L R k s) (cap c L R k s) ≤ O :=
    hO ▸ pairs_cap h hij c L R k 0 s r
  have hleft (k l : Fin 3) (s t : ℤˣ) :
      pairs i j ν (cap c L R k s) (cap c L R k s ∩ cap c L R l t) ≤ O :=
    (pairs_mono p subset_rfl Finset.inter_subset_left).trans (hself k s)
  have hright (k l : Fin 3) (s t : ℤˣ) :
      pairs i j ν (cap c L R l t) (cap c L R k s ∩ cap c L R l t) ≤ O :=
    (pairs_mono p subset_rfl Finset.inter_subset_right).trans (hself l t)
  have adj (k l : Fin 3) (s t : ℤˣ) (hkl : k ≠ l) :
      pairs i j ν (cap c L R k s) (cap c L R l t) ≤ G * (O + O) :=
    pairs_through h hij (hend k s) (hend l t) (hcard k s) (hcard l t) hM (hmass k l s t hkl) hA hB
      hG (hleft k l s t) (hright k l s t)
  by_cases hkl : k = l
  · subst hkl
    obtain ⟨l, hl⟩ := exists_ne k
    refine (pairs_through h hij (hend k s) (hend k t) (hcard k s) (hcard k t) hM
      (hmass k l s 1 hl.symm) hA hB hG (hleft k l s 1)
      ((pairs_mono p subset_rfl Finset.inter_subset_right).trans (adj k l t 1 hl.symm))).trans ?_
    have : 0 ≤ G * O := by positivity
    linarith
  · refine (adj k l s t hkl).trans ?_
    have : 0 ≤ G * ((1 + 2 * G) * O) := by positivity
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
