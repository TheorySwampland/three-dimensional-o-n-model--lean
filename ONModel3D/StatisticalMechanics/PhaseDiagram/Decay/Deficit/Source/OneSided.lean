module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Sided

/-! The three-point function with both ordinary ends behind the double label at a
record, discovery/front.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

open MeasureTheory
open Growth
open Tensor (shell)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)
open Threshold (BoundaryState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {ρ : ℝ}

theorem cap_charge (h : BoundaryState β ν) (hij : i ≠ j) {c A : ℝ} {L R Λ : ℕ} (hΛ₁ : 1 ≤ Λ)
    (hΛ₂ : 1 ≤ c * Λ) (hA : ∀ t : ℕ, R ≤ Λ * t → t ≤ Λ * R → axial i j ν t ≤ A)
    (k : Fin 3) (s : ℤˣ) (u : Site) (hu : u ∈ cap c L R k s) : charge i j 1 ν u ≤ A := by
  have p := profile h hij
  have h6 := cap_radius hu
  have h7 : R ≤ Λ * min (radius u) R := by
    rcases min_cases (radius u) R with ⟨h8, -⟩ | ⟨h8, -⟩ <;> rw [h8]
    · have h9 : (R:ℝ) ≤ Λ * radius u := by
        calc (R:ℝ) ≤ c * Λ * R := le_mul_of_one_le_left (Nat.cast_nonneg _) hΛ₂
          _ = Λ * (c * R) := by ring
          _ ≤ _ := by gcongr
      exact_mod_cast h9
    · exact Nat.le_mul_of_pos_left _ hΛ₁
  exact (p.axis_le u).trans ((p.anti (min_le_left _ _)).trans
    (hA _ h7 ((min_le_right _ _).trans (Nat.le_mul_of_pos_left _ hΛ₁))))

/-- The six caps cover a shell. -/
theorem shell_caps (h : BoundaryState β ν) (hij : i ≠ j) {a c X : ℝ} {L₁ L R : ℕ} (hca : c ≤ a)
    (hL : L₁ ≤ L) (hX : ∀ (k l : Fin 3) (s t : ℤˣ),
      pairs i j ν (cap c L R k s) (cap c L R l t) ≤ X) :
    ∑ u ∈ shell a L₁ R, ∑ v ∈ shell a L₁ R, triple i j ν 0 u v ≤ 36 * X := by
  have p := profile h hij
  have hcover (u : Site) (hu : u ∈ shell a L₁ R) :
      ∃ q : Fin 3 × ℤˣ, u ∈ cap c L R q.1 q.2 := by
    obtain ⟨h4, h5⟩ := mem_shell.mp hu
    obtain ⟨k, hk⟩ := exists_coord u
    refine ⟨(k, if 0 ≤ u k then 1 else -1), mem_cap.mpr ⟨h4.trans
      (Nat.mul_le_mul_right _ hL), ?_⟩⟩
    have h6 : ((((if 0 ≤ u k then 1 else -1 : ℤˣ) : ℤ)) * u k : ℤ) = (radius u : ℤ) := by
      split_ifs <;> simp <;> omega
    rw [h6]
    exact (mul_le_mul_of_nonneg_right hca (Nat.cast_nonneg _)).trans (by exact_mod_cast h5)
  have h1 : ∑ u ∈ shell a L₁ R, ∑ v ∈ shell a L₁ R, triple i j ν 0 u v ≤
      ∑ q : Fin 3 × ℤˣ, ∑ u ∈ cap c L R q.1 q.2, ∑ v ∈ shell a L₁ R, triple i j ν 0 u v :=
    cover_sum hcover fun u => Finset.sum_nonneg fun _ _ => p.triple_nonneg _ _ _
  have h2 (q : Fin 3 × ℤˣ) : ∑ u ∈ cap c L R q.1 q.2, ∑ v ∈ shell a L₁ R, triple i j ν 0 u v ≤
      6 * X := by
    have h3 : ∑ u ∈ cap c L R q.1 q.2, ∑ v ∈ shell a L₁ R, triple i j ν 0 u v ≤
        ∑ u ∈ cap c L R q.1 q.2, ∑ r : Fin 3 × ℤˣ, ∑ v ∈ cap c L R r.1 r.2, triple i j ν 0 u v :=
      Finset.sum_le_sum fun u _ => cover_sum hcover fun v => p.triple_nonneg _ _ _
    rw [Finset.sum_comm (s := cap c L R q.1 q.2) (t := (Finset.univ : Finset (Fin 3 × ℤˣ)))] at h3
    refine h3.trans ((Finset.sum_le_card_nsmul _ _ X fun r _ => hX q.1 r.1 q.2 r.2).trans_eq ?_)
    rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_units_int]
    norm_num
  refine h1.trans ((Finset.sum_le_card_nsmul _ _ (6 * X) fun q _ => h2 q).trans_eq ?_)
  rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_units_int]
  push_cast
  ring

/-- The one-sided lower bound. -/
theorem one_sided (h : BoundaryState β ν) (hij : i ≠ j) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (C₀ : ℝ) :
    ∃ (c m : ℝ) (L R₀ : ℕ), 0 < c ∧ 0 < m ∧ 1 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
      IsRecord (double i j ν) ρ C₀ R → m * R ^ 6 * axial i j ν R * double i j ν R ≤
        pairs i j ν (cap c L R 0 (-1)) (cap c L R 0 (-1)) := by
  have p := profile h hij
  obtain ⟨a, ha, L₁, m₁, hm₁, R₁, h₁⟩ := triple_average h hij hρ hρ' C₀
  obtain ⟨c₁, κ, R₂, hc₁, hκ, h₂⟩ := cap_mass h hij hρ C₀
  obtain ⟨c, hc, hca, hcc⟩ : ∃ c, 0 < c ∧ c ≤ a ∧ c ≤ c₁ :=
    ⟨min a c₁, lt_min ha hc₁, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨L, hL₁, hL₂⟩ : ∃ L, L₁ ≤ L ∧ 2 ≤ L := ⟨max L₁ 2, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨Λ, hΛ⟩ := exists_nat_ge (max 1 (1 / c))
  have hΛ₁ : 1 ≤ Λ := by exact_mod_cast (le_max_left _ _).trans hΛ
  have hΛ₂ : 1 ≤ c * Λ := by
    have := (le_max_right _ _).trans hΛ
    rwa [div_le_iff₀' hc] at this
  obtain ⟨K, R₃, hK, hR₃, h₃⟩ := record_comparable h hij hρ C₀ Λ
  obtain ⟨G, hG₀, hG⟩ : ∃ G : ℝ, 0 < G ∧ 2 * K * (2 * L + 1) ^ 3 = G * κ :=
    ⟨2 * K * (2 * L + 1) ^ 3 / κ, by positivity, by field_simp⟩
  obtain ⟨H, hH, hH'⟩ : ∃ H : ℝ, 0 < H ∧ 2 * G + G * (1 + 2 * G) = H := ⟨_, by positivity, rfl⟩
  refine ⟨c, m₁ / (36 * H), L, max R₁ (max R₂ R₃), hc, by positivity, by omega, fun R hR hrec => ?_⟩
  have hR₀ : (0:ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hcomp := h₃ R (by omega) hrec
  have hg := p.pos R
  have hend := cap_charge h hij (c := c) (L := L) hΛ₁ hΛ₂ fun t h7 h8 => (hcomp t h7 h8).1
  have all := caps_compare h hij (c := c) (L := L) (R := R) (A := K * axial i j ν R)
    (B := (2 * L + 1) ^ 3 * R ^ 3) (M := κ * R ^ 3 * axial i j ν R) (G := G) hend
    (cap_card c L (by omega)) (by positivity) (h₂ c L R hcc hL₂ (by omega) hrec)
    (by positivity) (by positivity) hG₀.le (by linear_combination (R:ℝ) ^ 3 * axial i j ν R * hG)
  rw [hH'] at all
  have h4 := (h₁ R (by omega) hrec).trans (shell_caps h hij hca hL₁
    fun k l s t => all k l s t (-1))
  generalize pairs i j ν (cap c L R 0 (-1)) (cap c L R 0 (-1)) = O at h4 ⊢
  calc _ = m₁ * (R:ℝ) ^ 6 * axial i j ν R * double i j ν R / (36 * H) := by ring
    _ ≤ O := (div_le_iff₀' (by positivity)).mpr (h4.trans_eq (by ring))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
