module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Shift

/-! Small shifts of one of two words separated by a plane, in terms of `Bounded`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Set
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {V W : List Atom} {R : ℕ} {δ L C g : ℝ}

theorem push_push (a b : Site) (W : List Atom) :
    (W.map (Atom.push (a + ·))).map (Atom.push (b + ·)) = W.map (Atom.push ((b + a) + ·)) := by
  rw [List.map_map]
  refine List.map_congr_left fun d _ => ?_
  cases d with
  | pole s x => simp [Atom.push,add_assoc]
  | wave s w =>
    simp only [Function.comp_apply,Atom.push,← Finsupp.mapDomain_comp]
    congr 2
    funext x
    simp [add_assoc]

theorem push_zero (W : List Atom) : W.map (Atom.push ((0 : Site) + ·)) = W := by
  have h (d : Atom) : d.push ((0 : Site) + ·) = d := by
    have h1 : ((0 : Site) + ·) = id := funext fun x => zero_add x
    rw [h1]
    cases d with
    | pole s x => rfl
    | wave s w => simp [Atom.push]
  rw [List.map_congr_left (g := id) fun d _ => h d,List.map_id]

/-- The sites read by a word. -/
def sites (W : List Atom) : Set Site := {x | ∃ d ∈ W, x ∈ d.region}

theorem sites_finite (W : List Atom) : (sites W).Finite := by
  have h : sites W = ⋃ d ∈ {d | d ∈ W}, (d.region : Set Site) := by
    ext x
    simp [sites]
  rw [h]
  exact (List.finite_toSet W).biUnion fun d _ => d.region.finite_toSet

theorem value_local (W : List Atom) (σ τ : SpinConfiguration N) (h : Set.EqOn σ τ (sites W)) :
    value i j ν R W σ = value i j ν R W τ := 
  value_congr fun d hd x hx => h (show x ∈ sites W from ⟨d,hd,hx⟩)

theorem norm_normal (m : Normal) (l : ℤ) : ‖l • m.v‖ ≤ |(l:ℝ)| := by
  have h := m.unit
  rw [dist_zero_right] at h
  refine (norm_zsmul_le _ _).trans ?_
  rw [h,mul_one,Int.norm_eq_abs]

/-- A shift by `s` steps outward. -/
theorem word_slide (hb : Bounded i j ν) (h : Threshold.BoundaryState β ν) (n : ℕ) (hδ : 0 < δ)
    (hg : 0 < g) (hL : 0 ≤ L) (C : ℝ) : ∃ (M : ℝ) (R₀ : ℕ), 0 < M ∧ ∀ R ≥ R₀,
      ∀ (m : Normal) (V W : List Atom) (k : ℤ) (s : ℕ), V.length ≤ n → W.length ≤ n →
        Spread δ L C R V → Spread δ L C R W → |(k:ℝ)| ≤ 3 * L * R →
        (∀ d ∈ V, ∀ x ∈ d.region, (m.ht x : ℝ) + g * R ≤ k) →
        (∀ d ∈ W, ∀ x ∈ d.region, (k:ℝ) + g * R ≤ m.ht x) →
          |mean i j ν R (V ++ W.map (Atom.push ((s:ℤ) • m.v + ·))) - mean i j ν R (V ++ W)| ≤
            M * (s / R) := by
  let κ := min δ (g / 2)
  have hκ : 0 < κ := by positivity
  let L' := L + g
  let Λ := 3 * L' + 3 * L
  obtain ⟨M₀,R₀,h1⟩ := hb (2 * n) κ Λ C hκ
  let M := max M₀ 1
  have hM : 0 < M := by positivity
  obtain ⟨R₁,hR₁⟩ := exists_nat_ge (4 / g)
  refine ⟨M * (4 / g),max (max R₀ R₁) 1,by positivity,
    fun R hR m V W k s hV hW hVs hWs hk hVk hWk => ?_⟩
  have hR0 : R₀ ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
  have hR' : (0:ℝ) < R := by exact_mod_cast hR1
  have hgR : 4 ≤ g * R := by
    have h2 : 4 / g ≤ (R:ℝ) := hR₁.trans (by
      exact_mod_cast ((le_max_right _ _).trans (le_max_left _ _)).trans hR)
    rwa [div_le_iff₀' hg] at h2
  set l := ⌊g * R / 4⌋₊
  have hl1 : (l:ℝ) ≤ g * R / 4 := Nat.floor_le (by positivity)
  have hl2 : g * R / 4 < l + 1 := Nat.lt_floor_add_one _
  have hl : 1 ≤ l := Nat.le_floor (by push_cast; linarith)
  have hκg : κ * R ≤ g * R / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_right δ (g / 2)) hR'.le
    linarith
  let W₀ := W.map (Atom.push ((-(l:ℤ)) • m.v + ·))
  have hreg {d : Atom} (hd : d ∈ W₀) {x : Site} (hx : x ∈ d.region) :
      (k:ℝ) + κ * R ≤ m.ht x := by
    obtain ⟨d',hd',rfl⟩ := List.mem_map.mp hd
    obtain ⟨y,hy,rfl⟩ := region_push hx
    have h2 := hWk d' hd' y hy
    rw [map_add,m.ht_zsmul_v]
    push_cast
    linarith
  have hH := held_one (i := i) (j := j) (ν := ν) (κ := κ) (Λ := Λ) (C := C) (R := R) (n := 2 * n)
    (M := M) fun A hA hAs => (h1 R hR0 A hA hAs).trans (le_max_left _ _)
  have hE (U : List Atom) (hU : U.length ≤ n) (hUs : Spread κ L' C R U) (e : ℝ)
      (he : e = 1 ∨ e = -1) (hs : ∀ d ∈ U, ∀ x ∈ d.region, e * m.ht x + κ * R ≤ e * k) :
      echo ν m k (value i j ν R U) ≤ M := by
    have h2 := echo_le (T := 3 * L) hH hU hUs hk le_rfl (by positivity) (by positivity) he
      (by simp) hs (by simp) continuous_const
    simpa only [one_mul] using h2
  have hVe := hE V hV (hVs.mono (min_le_left _ _) (by linarith)) 1 (.inl rfl) fun d hd x hx => by
    have := hVk d hd x hx
    linarith
  have hWs₀ : Spread κ L' C R W₀ := by
    refine (hWs.move (Λ := L') fun d hd x hx => ?_).mono (min_le_left _ _) le_rfl
    have h2 := (hWs.bounded d hd).2 x hx
    have h3 := norm_normal m (-(l:ℤ))
    push_cast at h3
    rw [abs_neg,Nat.abs_cast] at h3
    have h4 := norm_add_le ((-(l:ℤ)) • m.v) x
    have h5 : (l:ℝ) ≤ g * R := by linarith
    calc _ ≤ _ := h4
      _ ≤ g * R + L * R := add_le_add (h3.trans h5) h2
      _ = L' * R := by ring
  have hWe := hE W₀ (by simpa [W₀] using hW) hWs₀ (-1) (.inr rfl) fun d hd x hx => by
    have := hreg hd hx
    linarith
  have h2 := steps_bound (Growth.reflected h).1 (sites_finite V) (fun x ⟨d,hd,hx⟩ => by
      have h3 := hVk d hd x hx
      have h4 : (m.ht x : ℝ) ≤ k := by linarith
      exact_mod_cast h4) (continuous_value i j ν R V) (value_local V) (sites_finite W₀)
    (fun x ⟨d,hd,hx⟩ => by
      have h3 := hreg hd hx
      have h4 : (k:ℝ) ≤ m.ht x := by linarith [mul_pos hκ hR']
      exact_mod_cast h4) (continuous_value i j ν R W₀) (value_local W₀) hVe hWe hM.le hl s
  have h3 (t : ℤ) : pairing ν (value i j ν R V) (value i j ν R W₀) (((l:ℤ) + t) • m.v) =
      mean i j ν R (V ++ W.map (Atom.push (t • m.v + ·))) := by
    rw [pairing_value,push_push,← add_smul,show (l:ℤ) + t + -(l:ℤ) = t by ring]
  have h4 := h3 0
  have h5 := h3 s
  rw [add_zero,zero_smul,push_zero] at h4
  push_cast at h2
  rw [h4,h5,abs_sub_comm] at h2
  refine h2.trans ?_
  calc (s:ℝ) * (M / ((l:ℝ) + 1)) ≤ s * (M / (g * R / 4)) := by gcongr
    _ = _ := by
      field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
