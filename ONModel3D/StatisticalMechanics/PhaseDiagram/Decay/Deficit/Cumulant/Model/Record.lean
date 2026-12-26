module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Axial
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model.Choice
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model.Spread

/-! Theorem A of research/phase-diagram/work/deficit-merge.md at the records of the second charge:
the product of the cumulants of the amplitudes over disjoint blocks of labels is bounded by the
largest cost of a reachable state, with a power of `n` for every label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model

open Finset MeasureTheory

theorem branch_le {ι : Type} {D : Finset (Finset (Option ι))} {d : ℕ} (hd : 1 ≤ d)
    (h : ∑ B ∈ D, #B ≤ d) : (branch (initial D) : ℝ) ≤ (d:ℝ) ^ d := by
  have h1 : branch (initial D) ≤ d ^ ∑ B ∈ D, #B := by
    rw [← prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod fun B hB => ?_
    have h2 : #B ≤ d := (single_le_sum (f := fun B => #B) (fun _ _ => Nat.zero_le _) hB).trans h
    calc (#B - 1).factorial ≤ (#B - 1) ^ (#B - 1) := Nat.factorial_le_pow _
      _ ≤ d ^ (#B - 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ d ^ #B := Nat.pow_le_pow_right hd (Nat.sub_le _ _)
  exact_mod_cast h1.trans (Nat.pow_le_pow_right hd h)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- The parameters common to the ordinary, signed and reflected mergings.
The lower bound on the coefficient of the averaging norm is arbitrary. -/
theorem record_input (h : Setting β ν i j) {ε ρ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hρ : 0 ≤ ρ)
    (hρ' : 2 * ρ ≤ 5 / 2) (C₀ c₀ : ℝ) : ∃ c C : ℝ, ∃ a n₀ : ℕ, c₀ ≤ c ∧ ∀ n ≥ n₀,
      Large ε c a n ∧ ∀ R : ℕ, 1 ≤ R → IsRecord (double i j ν) ρ C₀ R →
        ∀ (L : ℝ) (J d : ℕ), L ≤ R → ((n:ℝ) ^ 20) ^ J ≤ L → 1 ≤ d → d ≤ n →
          let P := choice ε c a n d J L (double i j ν R * (R / L) ^ ρ) ρ
          P.Fits ∧ P.Small ∧ Input β i j ν C P ∧
            (∀ y, link ν.toMeasure (amp i j y) (amp i j y) ≤ C * P.size 0 ^ 2) ∧
            (P.M:ℝ) ^ P.J ≤ P.L := by
  obtain ⟨C, hC, hsp⟩ := spread_record h hρ' C₀
  let c := max (max 8 c₀) (640 * √(512 * C))
  have hc : 8 ≤ c := (le_max_left _ _).trans (le_max_left _ _)
  obtain ⟨a, n₀, hn₀⟩ := exists_large hε hε1 hc
  refine ⟨c,C,a,n₀,(le_max_right _ _).trans (le_max_left _ _),fun n hn =>
    ⟨hn₀ n hn, fun R hR hrec L J d hLR hJL hd1 hd => ?_⟩⟩
  have hg := hn₀ n hn
  have hx := hg.base
  have hx1 : (1:ℝ) ≤ n := by linarith
  have hx0 : (0:ℝ) < n := by linarith
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hL1 : 1 ≤ L := (one_le_pow₀ (one_le_pow₀ hx1)).trans hJL
  have hL0 := one_pos.trans_le hL1
  have hb : 0 < double i j ν R := (Growth.profile h.state h.ne).double_pos R
  set b := double i j ν R * (R / L) ^ ρ with hbd
  have hb0 : 0 < b := by positivity
  let P := choice ε c a n d J L b ρ
  have hP : P.Fits := hg.fits hd1 hd hL0 hb0 hρ
  have hS : P.Small := hg.small hd1 hd (by linarith)
  have hM : (P.M:ℝ) = (n:ℝ) ^ 20 := by change ((n ^ 20 : ℕ) : ℝ) = _; push_cast; rfl
  have hsize (r : ℕ) : P.size r = double i j ν R * ((R:ℝ) / ((P.M ^ r : ℕ) : ℝ)) ^ ρ := by
    change b * (L / (P.M:ℝ) ^ r) ^ ρ = _
    have := hP.M_pos
    rw [hbd, mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    push_cast
    congr 2; field_simp
  have hle (r : ℕ) (hr : r ≤ J) : P.M ^ r ≤ R := by
    have h1 : (P.M:ℝ) ^ r ≤ R := by
      rw [hM]
      exact ((pow_le_pow_right₀ (one_le_pow₀ hx1) hr).trans hJL).trans hLR
    exact_mod_cast h1
  have hpos (r : ℕ) : 1 ≤ P.M ^ r := Nat.one_le_pow _ _ (by have := hP.three; omega)
  have I : Input β i j ν C P := by
    refine ⟨h, hC.le, fun r _ hr => ?_, ?_⟩
    · rw [hsize r]; exact (hsp R hrec _ (hpos r) (hle r hr)).1
    · change 640 ^ 2 * (512 * ((a * d : ℕ) : ℝ) ^ 12 * C) ≤ (c * ((a * d : ℕ) : ℝ) ^ 6) ^ 2
      have h1 : 640 ^ 2 * (512 * C) ≤ c ^ 2 := by
        have h2 : 640 * √(512 * C) ≤ c := le_max_right _ _
        have h3 := pow_le_pow_left₀ (by positivity) h2 2
        rwa [mul_pow, Real.sq_sqrt (by positivity)] at h3
      calc _ = 640 ^ 2 * (512 * C) * ((a * d : ℕ) : ℝ) ^ 12 := by ring
        _ ≤ c ^ 2 * ((a * d : ℕ) : ℝ) ^ 12 := by gcongr
        _ = _ := by ring
  have h0 (y : Site) : link ν.toMeasure (amp i j y) (amp i j y) ≤ C * P.size 0 ^ 2 := by
    rw [hsize 0, pow_zero, Nat.cast_one, div_one]
    exact (hsp R hrec 1 le_rfl hR).2 y
  exact ⟨hP,hS,I,h0,by change (P.M:ℝ) ^ J ≤ L; rw [hM]; exact hJL⟩

/-- Conversion of the common product of capacities, the number of branches
and the terminal scale into a power of the counting parameter. -/
theorem record_price {ε c L b ρ : ℝ} {a n d J : ℕ} {ι : Type} [Fintype ι]
    {D : Finset (Finset (Option ι))} (hg : Large ε c a n) (hP : (choice ε c a n d J L b ρ).Fits)
    (hd : d ≤ n) (hcov : ∀ k, ∃ B ∈ D, some k ∈ B) (hl : ∑ B ∈ D, #B ≤ d)
    {Z₀ : ℝ} (hZ₀ : 0 ≤ Z₀) :
    let P := choice ε c a n d J L b ρ
    2 * branch (initial D) * (((P.d:ℝ) ^ 2 * (2 * P.d : ℕ)) ^ P.d *
        (16 * P.M * P.Λ ^ 3 * P.β) ^ Fintype.card ι * Z₀ *
          (P.L / P.M ^ P.J) ^ (P.ρ * Fintype.card ι)) ≤
      (n:ℝ) ^ (48 * d) * b ^ Fintype.card ι *
        (L / ((n:ℝ) ^ 20) ^ J) ^ (ρ * Fintype.card ι) * Z₀ := by
  classical
  let P := choice ε c a n d J L b ρ
  have hx := hg.base
  have hx1 : (1:ℝ) ≤ n := by linarith
  have hx0 : (0:ℝ) < n := by linarith
  have hd1 : 1 ≤ d := hP.d
  have hb0 : 0 < b := hP.β
  have hL0 : 0 < L := hP.L
  have hM : (P.M:ℝ) = (n:ℝ) ^ 20 := by change ((n ^ 20 : ℕ) : ℝ) = _; push_cast; rfl
  have hm : Fintype.card ι ≤ d := by
    have h1 : univ.map .some ⊆ D.biUnion id := fun q hq => by
      obtain ⟨k, -, rfl⟩ := mem_map.1 hq
      obtain ⟨B, hB, hk⟩ := hcov k
      exact mem_biUnion.2 ⟨B, hB, hk⟩
    have h2 := (card_le_card h1).trans card_biUnion_le
    rw [card_map, card_univ] at h2
    exact h2.trans hl
  have hd' : (d:ℝ) ≤ n := by exact_mod_cast hd
  have e1 : (branch (initial D) : ℝ) ≤ (n:ℝ) ^ d :=
    (branch_le hd1 hl).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hd' _)
  have e2 : ((P.d:ℝ) ^ 2 * (2 * P.d : ℕ)) ^ P.d ≤ (n:ℝ) ^ (4 * d) := by
    change ((d:ℝ) ^ 2 * (2 * d : ℕ)) ^ d ≤ _
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    push_cast
    calc (d:ℝ) ^ 2 * (2 * d) ≤ (n:ℝ) ^ 2 * (n * n) := by gcongr; linarith
      _ = _ := by ring
  have e3 : (16 * P.M * P.Λ ^ 3 * P.β) ^ Fintype.card ι ≤ (n:ℝ) ^ (42 * d) * b ^ Fintype.card ι := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hb0.le _)
    have h1 : P.Λ ≤ (n:ℝ) ^ 7 := hg.norm_le hd
    have h2 : 0 ≤ P.Λ := zero_le_one.trans hP.one
    have h3 : 16 * (P.M:ℝ) * P.Λ ^ 3 ≤ (n:ℝ) ^ 42 := by
      rw [hM]
      calc 16 * (n:ℝ) ^ 20 * P.Λ ^ 3 ≤ (n:ℝ) * (n:ℝ) ^ 20 * ((n:ℝ) ^ 7) ^ 3 := by
            gcongr; linarith
        _ = _ := by ring
    calc _ ≤ ((n:ℝ) ^ 42) ^ Fintype.card ι := pow_le_pow_left₀ (by positivity) h3 _
      _ = (n:ℝ) ^ (42 * Fintype.card ι) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hx1 (Nat.mul_le_mul_left _ hm)
  have e4 : (2:ℝ) ≤ (n:ℝ) ^ d := (by linarith : (2:ℝ) ≤ n).trans (le_self_pow₀ hx1 (by omega))
  dsimp only
  have e5 : (P.L / (P.M:ℝ) ^ P.J) = L / ((n:ℝ) ^ 20) ^ J := by rw [hM]; rfl
  have e6 : 0 ≤ (L / ((n:ℝ) ^ 20) ^ J) ^ (ρ * Fintype.card ι) := by positivity
  have hΛ := zero_le_one.trans hP.one
  have hβ := hP.β.le
  rw [e5]
  change 2 * (branch (initial D) : ℝ) * (_ * _ * Z₀ * (L / ((n:ℝ) ^ 20) ^ J) ^ (ρ * Fintype.card ι)) ≤ _
  calc _ ≤ (n:ℝ) ^ d * (n:ℝ) ^ d * ((n:ℝ) ^ (4 * d) * ((n:ℝ) ^ (42 * d) * b ^ Fintype.card ι) * Z₀ *
        (L / ((n:ℝ) ^ 20) ^ J) ^ (ρ * Fintype.card ι)) := by gcongr
    _ = _ := by
        rw [show 48 * d = d + d + 4 * d + 42 * d by ring, pow_add, pow_add, pow_add]; ring

/-- Theorem A at a record `R`, for a scale `L` up to `R`, the layers `n ^ (20 l)` for `l ≤ J`, and at
most `n` labels together with the insertion `Z`. -/
theorem merge_record (h : Setting β ν i j) {ε ρ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hρ : 0 ≤ ρ)
    (hρ' : 2 * ρ ≤ 5 / 2) (C₀ : ℝ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ R : ℕ, 1 ≤ R →
      IsRecord (double i j ν) ρ C₀ R → ∀ (L : ℝ) (J d : ℕ), L ≤ R → ((n:ℝ) ^ 20) ^ J ≤ L →
        1 ≤ d → d ≤ n → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (x : ι → Site) (E : Set Site)
          (Z : SpinConfiguration N → ℝ), Tame Z → ∫ σ, Z σ ^ 2 ∂ν.toMeasure ≤ 1 →
            Measurable[sites E] Z → ∀ D : Finset (Finset (Option ι)), Family D →
              (∀ k, ∃ B ∈ D, some k ∈ B) → ∑ B ∈ D, #B ≤ d → ∀ Z₀ : ℝ,
                (∀ t s, Reach ⟨x, fun _ _ => True, fun l => ((n ^ 20 : ℕ) : ℝ) ^ l, fun l =>
                    Apart x E (((n ^ 20 : ℕ) : ℝ) ^ 10 * ((n ^ 20 : ℕ) : ℝ) ^ l *
                      max 1 (L / ((n ^ 20 : ℕ) : ℝ) ^ l) ^ ε)⟩ 0 J (initial D) t s →
                  cost ((n ^ 20 : ℕ) : ℝ) L ρ ε J t s ≤ Z₀) →
                |∏ B ∈ D, cum ν.toMeasure (fun k => k.elim Z fun k => amp i j (x k)) B| ≤
                  (n:ℝ) ^ (48 * d) * (double i j ν R * (R / L) ^ ρ) ^ Fintype.card ι *
                    (L / ((n:ℝ) ^ 20) ^ J) ^ (ρ * Fintype.card ι) * Z₀ := by
  obtain ⟨c,C,a,n₀,_,hinput⟩ := record_input h hε hε1 hρ hρ' C₀ 8
  refine ⟨n₀, fun n hn R hR hrec L J d hLR hJL hd1 hd ι _ _ x E Z hZ hZ2 hZE D hD hcov hl Z₀ hW => ?_⟩
  obtain ⟨hg,hdata⟩ := hinput n hn
  obtain ⟨hP,hS,I,h0,hJ⟩ := hdata R hR hrec L J d hLR hJL hd1 hd
  have hsig := Current.signed h.state
  have hmain := cumulant_bound hsig.1 hsig.2.1 hP hS I h0 hJ x hZ hZ2 hZE hD hcov hl
    (Z₀ := Z₀) (fun t s hs => hW t s hs)
  have hn0 : (0:ℝ) < n := by linarith [hg.base]
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hJL
  have hZ₀ : 0 ≤ Z₀ := le_trans (by unfold cost; positivity) (hW 0 _ .start)
  exact hmain.trans (record_price hg hP hd hcov hl hZ₀)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model
end
