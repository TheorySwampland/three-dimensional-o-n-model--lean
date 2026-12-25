module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Slide

/-! Small shifts, in either sense, of a word near a point against a word near another point
on the same coordinate line. The planes are orthogonal to the line or face diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R : ℕ} {δ L C g : ℝ}

/-- Shifts in both senses of the word above the plane. -/
theorem word_above (hb : Bounded i j ν) (h : Threshold.BoundaryState β ν) (n : ℕ) (hδ : 0 < δ)
    (hg : 0 < g) (hL : 0 ≤ L) (C : ℝ) : ∃ (M : ℝ) (R₀ : ℕ), 0 < M ∧ ∀ R ≥ R₀,
      ∀ (m : Normal) (V W : List Atom) (k s : ℤ), V.length ≤ n → W.length ≤ n →
        Spread δ L C R V → Spread δ L C R W → |(k:ℝ)| ≤ 3 * L * R → |(s:ℝ)| ≤ g / 2 * R →
        (∀ d ∈ V, ∀ x ∈ d.region, (m.ht x : ℝ) + 2 * g * R ≤ k) →
        (∀ d ∈ W, ∀ x ∈ d.region, (k:ℝ) + 2 * g * R ≤ m.ht x) →
          |mean i j ν R (V ++ W.map (Atom.push (s • m.v + ·))) - mean i j ν R (V ++ W)| ≤
            M * (|(s:ℝ)| / R) := by
  obtain ⟨M,R₀,hM,h1⟩ := word_slide hb h n hδ hg (by positivity : 0 ≤ L + g) C
  refine ⟨M,R₀,hM,fun R hR m V W k s hV hW hVs hWs hk hs hVk hWk => ?_⟩
  have hR' : (0:ℝ) ≤ R := Nat.cast_nonneg R
  have hLg : L ≤ L + g := by linarith
  have hk' : |(k:ℝ)| ≤ 3 * (L + g) * R := hk.trans (by gcongr)
  have hgR : 0 ≤ g * R := by positivity
  have hVk' : ∀ d ∈ V, ∀ x ∈ d.region, (m.ht x : ℝ) + g * R ≤ k := fun d hd x hx => by
    have := hVk d hd x hx
    linarith
  rcases Int.le_total 0 s with h0 | h0
  · obtain ⟨t,rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have h2 := h1 R hR m V W k t hV hW (hVs.mono le_rfl hLg) (hWs.mono le_rfl hLg) hk' hVk'
      fun d hd x hx => by
        have := hWk d hd x hx
        linarith
    simpa using h2
  · obtain ⟨t,ht⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr h0)
    obtain rfl : s = -(t:ℤ) := by omega
    have hst : |((-(t:ℤ) : ℤ) : ℝ)| = t := by simp
    rw [hst] at hs ⊢
    let W' := W.map (Atom.push ((-(t:ℤ)) • m.v + ·))
    have h2 := h1 R hR m V W' k t hV (by simpa [W'] using hW) (hVs.mono le_rfl hLg)
      (hWs.move (Λ := L + g) fun d hd x hx => by
        have h3 := (hWs.bounded d hd).2 x hx
        have h4 := norm_normal m (-(t:ℤ))
        rw [hst] at h4
        have h5 := norm_add_le ((-(t:ℤ)) • m.v) x
        calc _ ≤ _ := h5
          _ ≤ g / 2 * R + L * R := add_le_add (h4.trans hs) h3
          _ ≤ (L + g) * R := by nlinarith) hk' hVk' fun d hd x hx => by
        obtain ⟨d',hd',rfl⟩ := List.mem_map.mp hd
        obtain ⟨y,hy,rfl⟩ := region_push hx
        have h3 := hWk d' hd' y hy
        rw [map_add,m.ht_zsmul_v]
        push_cast
        linarith
    have h3 : W'.map (Atom.push ((t:ℤ) • m.v + ·)) = W := by
      rw [push_push,← add_smul,add_neg_cancel,zero_smul,push_zero]
    rw [h3,abs_sub_comm] at h2
    exact h2

theorem mean_swap (V W : List Atom) : mean i j ν R (V ++ W) = mean i j ν R (W ++ V) :=
  mean_append_comm V W

/-- Shifts in both senses, on either side of the plane. -/
theorem word_shift (hb : Bounded i j ν) (h : Threshold.BoundaryState β ν) (n : ℕ) (hδ : 0 < δ)
    (hg : 0 < g) (hL : 0 ≤ L) (C : ℝ) : ∃ (M : ℝ) (R₀ : ℕ), 0 < M ∧ ∀ R ≥ R₀,
      ∀ (m : Normal) (V W : List Atom) (k s : ℤ), V.length ≤ n → W.length ≤ n →
        Spread δ L C R V → Spread δ L C R W → |(k:ℝ)| ≤ 3 * L * R → |(s:ℝ)| ≤ g / 2 * R →
        ((∀ d ∈ V, ∀ x ∈ d.region, (m.ht x : ℝ) + 2 * g * R ≤ k) ∧
          (∀ d ∈ W, ∀ x ∈ d.region, (k:ℝ) + 2 * g * R ≤ m.ht x) ∨
        (∀ d ∈ W, ∀ x ∈ d.region, (m.ht x : ℝ) + 2 * g * R ≤ k) ∧
          (∀ d ∈ V, ∀ x ∈ d.region, (k:ℝ) + 2 * g * R ≤ m.ht x)) →
          |mean i j ν R (V ++ W.map (Atom.push (s • m.v + ·))) - mean i j ν R (V ++ W)| ≤
            M * (|(s:ℝ)| / R) := by
  obtain ⟨M,R₀,hM,h1⟩ := word_above hb h n hδ hg hL C
  refine ⟨M,R₀,hM,fun R hR m V W k s hV hW hVs hWs hk hs hside => ?_⟩
  rcases hside with ⟨h2,h3⟩ | ⟨h2,h3⟩
  · exact h1 R hR m V W k s hV hW hVs hWs hk hs h2 h3
  · have h4 := h1 R hR m W V k (-s) hW hV hWs hVs hk (by simpa using hs) h2 h3
    have h5 : mean i j ν R (V ++ W.map (Atom.push (s • m.v + ·))) =
        mean i j ν R (W ++ V.map (Atom.push ((-s) • m.v + ·))) := by
      rw [← mean_push h.stationary (W ++ V.map (Atom.push ((-s) • m.v + ·))) (s • m.v),
        List.map_append,push_push,← add_smul,add_neg_cancel,zero_smul,push_zero,mean_swap]
    rw [h5,mean_swap V W]
    simpa using h4

/-- All sites of a word are close to a point. -/
def Close (R : ℕ) (ρ : ℝ) (q : Space) (W : List Atom) : Prop :=
  ∀ d ∈ W, ∀ x ∈ d.region, ∀ l, |(x l : ℝ) - R * q l| ≤ ρ * R

/-- The heights of a normal near two points on a coordinate line. -/
theorem axial_step (hb : Bounded i j ν) (h : Threshold.BoundaryState β ν) (n : ℕ) (hδ : 0 < δ)
    (hL : 0 ≤ L) (C : ℝ) {p q : Space} {a : Fin 3} (hpq : ∀ l, l ≠ a → p l = q l) {t : ℝ}
    (ht : 0 < t) (hta : |q a - p a| = t) (hpL : ∀ l, |p l| ≤ L / 2) (hqL : ∀ l, |q l| ≤ L / 2) :
    ∃ (M : ℝ) (R₀ : ℕ), 0 < M ∧ ∀ R ≥ R₀, ∀ (m : Normal) (c : Fin 3 → ℝ),
      (∀ x : Site, (m.ht x : ℝ) = ∑ l, c l * x l) → ∑ l, |c l| ≤ 2 → 1 ≤ c a →
      ∀ (V W : List Atom) (s : ℤ), V.length ≤ n → W.length ≤ n → Spread δ L C R V →
        Spread δ L C R W → Close R (t / 16) p V → Close R (t / 16) q W → |(s:ℝ)| ≤ t / 32 * R →
          |mean i j ν R (V ++ W.map (Atom.push (s • m.v + ·))) - mean i j ν R (V ++ W)| ≤
            M * (|(s:ℝ)| / R) := by
  obtain ⟨M,R₀,hM,h1⟩ := word_shift hb h n hδ (by positivity : 0 < t / 16) hL C
  obtain ⟨R₁,hR₁⟩ := exists_nat_ge (max (8 / t) (1 / (L + 1)))
  refine ⟨M,max R₀ (max R₁ 1),hM,fun R hR m c hc hc2 hca V W s hV hW hVs hWs hVp hWq hs => ?_⟩
  have hR1 : 1 ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hR' : (0:ℝ) < R := by exact_mod_cast hR1
  have htR : 8 ≤ t * R := by
    have h2 : 8 / t ≤ (R:ℝ) := (le_max_left _ _).trans (hR₁.trans (by
      exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hR))
    rwa [div_le_iff₀' ht] at h2
  let H (u : Space) : ℝ := ∑ l, c l * u l
  have hH {W : List Atom} {u : Space} (hW : Close R (t / 16) u W) {d : Atom} (hd : d ∈ W)
      {x : Site} (hx : x ∈ d.region) : |(m.ht x : ℝ) - R * H u| ≤ t / 8 * R := by
    have h2 : (m.ht x : ℝ) - R * H u = ∑ l, c l * ((x l : ℝ) - R * u l) := by
      rw [hc,Finset.mul_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [h2]
    calc _ ≤ ∑ l, |c l * ((x l : ℝ) - R * u l)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l, |c l| * (t / 16 * R) := Finset.sum_le_sum fun l _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hW d hd x hx l) (abs_nonneg _)
      _ = (∑ l, |c l|) * (t / 16 * R) := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * (t / 16 * R) := by gcongr
      _ = _ := by ring
  have hHq : H q - H p = c a * (q a - p a) := by
    simp only [H]
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single a (fun l _ hl => by rw [hpq l hl,sub_self])
      (by simp)]
    ring
  let k : ℤ := ⌊(R:ℝ) * ((H p + H q) / 2)⌋
  have hk1 := Int.floor_le ((R:ℝ) * ((H p + H q) / 2))
  have hk2 := Int.lt_floor_add_one ((R:ℝ) * ((H p + H q) / 2))
  have hbound {u : Space} (hu : ∀ l, |u l| ≤ L / 2) : |H u| ≤ L := by
    calc _ ≤ ∑ l, |c l * u l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l, |c l| * (L / 2) := Finset.sum_le_sum fun l _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hu l) (abs_nonneg _)
      _ = (∑ l, |c l|) * (L / 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * (L / 2) := by gcongr
      _ = L := by ring
  have htL : t ≤ L := by
    rw [← hta]
    have := abs_sub (q a) (p a)
    linarith [hpL a,hqL a]
  have hkL : |(k:ℝ)| ≤ 3 * L * R := by
    have h2 := abs_le.mp (hbound hpL)
    have h3 := abs_le.mp (hbound hqL)
    have h4 : (R:ℝ) * ((H p + H q) / 2) ≤ R * L := by
      gcongr
      linarith
    have h5 : (R:ℝ) * (-L) ≤ R * ((H p + H q) / 2) := by
      gcongr
      linarith
    have h6 : 8 ≤ L * R := htR.trans (by gcongr)
    rw [abs_le]
    constructor <;> linarith
  refine h1 R ((le_max_left _ _).trans hR) m V W k s hV hW hVs hWs hkL
    (hs.trans_eq (by ring)) ?_
  have hsep : t * R ≤ R * |H q - H p| := by
    rw [hHq,abs_mul,hta,mul_comm t]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ht.le (hca.trans (le_abs_self _))) hR'.le
  have hall {W : List Atom} {u : Space} (hW : Close R (t / 16) u W) {d : Atom} (hd : d ∈ W)
      {x : Site} (hx : x ∈ d.region) := abs_le.mp (hH hW hd hx)
  rcases le_total (H p) (H q) with h2 | h2
  · rw [abs_of_nonneg (sub_nonneg.mpr h2)] at hsep
    refine .inl ⟨fun d hd x hx => ?_,fun d hd x hx => ?_⟩
    · have h3 := (hall hVp hd hx).2
      linarith
    · have h3 := (hall hWq hd hx).1
      linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h2)] at hsep
    refine .inr ⟨fun d hd x hx => ?_,fun d hd x hx => ?_⟩
    · have h3 := (hall hWq hd hx).2
      linarith
    · have h3 := (hall hVp hd hx).1
      linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
