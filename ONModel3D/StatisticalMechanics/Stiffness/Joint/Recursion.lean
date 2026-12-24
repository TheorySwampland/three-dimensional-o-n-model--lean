module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Cell
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Separated

/-! The current tested by a curl is contracted with one factor of a power of a
field. Divide the curl into small tiles. On each tile split the field into a near
part, supported on a fixed multiple of the tile, and a far part. The far part alone
gives zero and the term linear in the near part factorizes. A term with two near
factors costs `ε^(7/2)`, and there are only `O(ε^(-3))` tiles. No separate analysis
of coinciding points is needed beyond one pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.System

open Filter QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase.Wick
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped Topology

variable {𝒜 : Type} [CommRing 𝒜] [Algebra ℝ 𝒜] {κ c m : ℝ} {S : System 𝒜 κ c m}

/-- A curl and one further field factorize from fields with supports away from the curl. -/
def PairFactors (S : System 𝒜 κ c m) : Prop :=
  ∀ {h : Fin 3 → RealTest}, Compact h → ∀ {w : Test}, Compact w → ∀ {n : ℕ} (v : Fin n → Test),
    (∀ i, Compact (v i)) → (∀ i a j, Disjoint (tsupport (⇑(h j))) (tsupport (⇑(v i a)))) →
      S.mean (S.field (cur (curl h)) * S.field w * ∏ i, S.field (v i)) =
        S.mean (S.field (cur (curl h)) * S.field w) * S.mean (∏ i, S.field (v i))

/-- The error on one tile. -/
theorem exists_tile_error (hp : PairFactors S) {ψ : RealTest} (hout : ∀ x, 2 < ‖x‖ → ψ x = 0)
    {h : Fin 3 → RealTest} (hh : Compact h) {v : Test} (hv : Compact v) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : Tile,
      |S.mean (S.field (cur (curl (cut (tile ψ i.1.val i.1.property.1 i.2) h))) *
          S.field v ^ (n+1)) -
        (n+1 : ℕ) * S.mean (S.field (cur (curl (cut (tile ψ i.1.val i.1.property.1 i.2) h))) *
          S.field v) * S.mean (S.field v ^ n)| ≤ C * (i.1.val^3 * Real.sqrt i.1.val) := by
  let D (i : Tile) := S.field (cur (curl (cut (tile ψ i.1.val i.1.property.1 i.2) h)))
  let A (i : Tile) := S.field (cut (enlarge i.1.val i.1.property.1 i.2) v)
  let B (i : Tile) := S.field (v - cut (enlarge i.1.val i.1.property.1 i.2) v)
  have hX (i : Tile) : S.field v = A i + B i := by
    rw [← map_add, add_sub_cancel]
  have h0 (i : Tile) : 0 ≤ i.1.val := i.1.property.1.le
  have h03 (i : Tile) : 0 ≤ i.1.val^3 := pow_nonneg (h0 i) 3
  have hD : HasScale S (fun i : Tile => i.1.val) D := hasScale_curl hout hh
  have hA : HasScale S (fun i : Tile => i.1.val^3) A := hasScale_cell hv
  have hA1 : HasScale S (fun _ : Tile => 1) A := by
    intro k
    obtain ⟨C, hC, h1⟩ := hA k
    refine ⟨C, hC, fun i => (h1 i).trans (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
    exact pow_le_pow_left₀ (h03 i) (pow_le_one₀ (h0 i) i.1.property.2) k
  have hXs : HasScale S (fun _ : Tile => 1) fun _ => S.field v := hasScale_const _
  have hB : HasScale S (fun _ : Tile => 1) B := by
    have h1 := ((hasScale_const (S := S) (ι := Tile) (-1)).mul (fun _ => zero_le_one)
      (fun _ => zero_le_one) hA1).congr fun _ => one_mul 1
    have h2 := hXs.add (fun _ => zero_le_one) h1
    refine fun k => ?_
    obtain ⟨C, hC, h3⟩ := h2 k
    refine ⟨C, hC, fun i => ?_⟩
    have h4 := h3 i
    have h5 : S.field v + -1 * A i = B i := by
      rw [hX i]
      ring
    dsimp only at h4 ⊢
    rwa [h5] at h4
  have hBs (i : Tile) : Compact (v - cut (enlarge i.1.val i.1.property.1 i.2) v) := fun a =>
    (hv a).isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_sub_testMul _ _)
  have hdis (i : Tile) (a) (j : Fin 3) :
      Disjoint (tsupport (⇑(cut (tile ψ i.1.val i.1.property.1 i.2) h j)))
        (tsupport (⇑((v - cut (enlarge i.1.val i.1.property.1 i.2) v) a))) :=
    (disjoint_tile_sub_enlarge hout i.1.property.1 i.2 (v a)).mono_left
      (tsupport_testMul_left _ _)
  have hc (i : Tile) := hh.cut (tile ψ i.1.val i.1.property.1 i.2)
  have hsep (i : Tile) (k : ℕ) : S.mean (D i * B i ^ (k+1)) = 0 := by
    have h1 := S.separated (hc i) (fun _ : Fin (k+1) => _) (fun _ => hBs i) fun _ => hdis i
    rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  have hpair (i : Tile) : S.mean (D i * A i * B i ^ n) = S.mean (D i * A i) * S.mean (B i ^ n) := by
    have h1 := hp (hc i) (hv.cut (enlarge i.1.val i.1.property.1 i.2)) (fun _ : Fin n => _)
      (fun _ => hBs i) fun _ => hdis i
    rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  have hlin (i : Tile) : S.mean (D i * S.field v) = S.mean (D i * A i) := by
    have h1 := hsep i 0
    rw [zero_add, pow_one] at h1
    rw [hX i, mul_add, map_add, h1, add_zero]
  have hAA := hA.mul h03 h03 hA
  have hR := ((hD.mul h0 (fun i => mul_nonneg (h03 i) (h03 i)) hAA).mul
    (fun i => mul_nonneg (h0 i) (mul_nonneg (h03 i) (h03 i))) (fun _ => zero_le_one)
    (hXs.secondRest hB n)).mean
  have hDA := (hD.mul h0 h03 hA).mean
  have hAQ := (hA.mul h03 (fun _ => zero_le_one) (hXs.firstRest hB n)).mean
  obtain ⟨C₁, hC₁, h1⟩ := hR
  obtain ⟨C₂, hC₂, h2⟩ := hDA
  obtain ⟨C₃, hC₃, h3⟩ := hAQ
  refine ⟨Real.sqrt C₁ + (n+1 : ℕ) * (Real.sqrt C₂ * Real.sqrt C₃), by positivity, fun i => ?_⟩
  set e := i.1.val with he
  have he0 : 0 < e := i.1.property.1
  have hs := Real.sq_sqrt (h0 i)
  have hr := Real.sqrt_nonneg e
  have e1 : |S.mean (D i * (A i * A i) * secondRest (S.field v) (B i) n)| ≤
      Real.sqrt C₁ * (e^3 * Real.sqrt e) := by
    refine abs_le_of_sq_le_sq ((h1 i).trans_eq ?_) (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hC₁.le, hs]
    ring
  have e2 : |S.mean (D i * A i)| ≤ Real.sqrt C₂ * e^2 := by
    refine abs_le_of_sq_le_sq ((h2 i).trans_eq ?_) (by positivity)
    rw [mul_pow, Real.sq_sqrt hC₂.le]
    ring
  have e3 : |S.mean (A i * firstRest (S.field v) (B i) n)| ≤
      Real.sqrt C₃ * (e * Real.sqrt e) := by
    refine abs_le_of_sq_le_sq ((h3 i).trans_eq ?_) (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hC₃.le, hs]
    ring
  have f1 : S.mean (D i * S.field v ^ (n+1)) = (n+1 : ℕ) * (S.mean (D i * A i) * S.mean (B i ^ n)) +
      S.mean (D i * (A i * A i) * secondRest (S.field v) (B i) n) := by
    have h4 := pow_eq_secondRest (A i) (B i) n
    rw [← hX i] at h4
    have h5 : D i * S.field v ^ (n+1) = D i * B i ^ (n+1) + (n+1 : ℕ) • (D i * A i * B i ^ n) +
        D i * (A i * A i) * secondRest (S.field v) (B i) n := by
      rw [h4, nsmul_eq_mul]
      ring
    rw [h5, map_add, map_add, hsep, zero_add, map_nsmul, nsmul_eq_mul, hpair]
  have f2 : S.mean (S.field v ^ n) = S.mean (B i ^ n) +
      S.mean (A i * firstRest (S.field v) (B i) n) := by
    have h4 := pow_eq_firstRest (A i) (B i) n
    rw [← hX i] at h4
    rw [h4, map_add]
  change |S.mean (D i * S.field v ^ (n+1)) - (n+1 : ℕ) * S.mean (D i * S.field v) *
    S.mean (S.field v ^ n)| ≤ _
  rw [f1, f2, hlin]
  have f3 : ((n+1 : ℕ) : ℝ) * (S.mean (D i * A i) * S.mean (B i ^ n)) +
      S.mean (D i * (A i * A i) * secondRest (S.field v) (B i) n) -
      (n+1 : ℕ) * S.mean (D i * A i) * (S.mean (B i ^ n) +
        S.mean (A i * firstRest (S.field v) (B i) n)) =
      S.mean (D i * (A i * A i) * secondRest (S.field v) (B i) n) -
        (n+1 : ℕ) * (S.mean (D i * A i) * S.mean (A i * firstRest (S.field v) (B i) n)) := by ring
  rw [f3]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, Nat.abs_cast, add_mul]
  refine add_le_add e1 ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul e2 e3 (abs_nonneg _) (by positivity)).trans_eq ?_)
    (Nat.cast_nonneg _)
  ring

/-- The recursion for a curl against the powers of any field. -/
theorem curl_recursion (hp : PairFactors S) {h : Fin 3 → RealTest} (hh : Compact h) {v : Test}
    (hv : Compact v) (n : ℕ) :
    S.mean (S.field (cur (curl h)) * S.field v ^ (n+1)) =
      (n+1 : ℕ) * S.mean (S.field (cur (curl h)) * S.field v) * S.mean (S.field v ^ n) := by
  obtain ⟨ψ, _, _, hout, hs⟩ := exists_partition_bump
  obtain ⟨C, hC, hb⟩ := exists_tile_error hp hout hh hv n
  have hK : IsCompact (⋃ j, tsupport (⇑(h j))) := isCompact_iUnion fun j => (hh j).isCompact
  obtain ⟨W, hW, hw⟩ := exists_tile_window ψ hout hs hK
  let F : 𝒜 → ℝ := fun d => S.mean (d * S.field v ^ (n+1)) -
    (n+1 : ℕ) * S.mean (d * S.field v) * S.mean (S.field v ^ n)
  have hF (s : Finset Site) (d : Site → 𝒜) : F (∑ k ∈ s, d k) = ∑ k ∈ s, F (d k) := by
    simp only [F, Finset.sum_mul, map_sum, Finset.mul_sum, Finset.sum_sub_distrib]
  suffices hz : F (S.field (cur (curl h))) = 0 from sub_eq_zero.mp hz
  apply abs_nonpos_iff.mp
  have ht : Tendsto (fun ε : ℝ => W * C * Real.sqrt ε) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Continuous fun ε : ℝ => W * C * Real.sqrt ε := by fun_prop
    simpa only [Real.sqrt_zero, mul_zero] using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with ε hε hε1
  obtain ⟨s, hcard, hsum⟩ := hw ε hε (le_of_lt hε1)
  have h1 : S.field (cur (curl h)) = ∑ k ∈ s, S.field (cur (curl (cut (tile ψ ε hε k) h))) := by
    have h2 : h = ∑ k ∈ s, cut (tile ψ ε hε k) h := by
      funext j
      rw [Finset.sum_apply]
      exact (sum_testMul_tile (h j) fun x hx => hsum x (Set.mem_iUnion.mpr ⟨j, hx⟩)).symm
    conv_lhs => rw [h2, ← curlLinear_apply, map_sum, map_sum, map_sum]
    rfl
  rw [h1, hF]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ =>
    hb (⟨ε, hε, le_of_lt hε1⟩, k)).trans ?_)
  dsimp only
  rw [Finset.sum_const, nsmul_eq_mul]
  calc
    _ = ((s.card : ℝ) * ε^3) * (C * Real.sqrt ε) := by ring
    _ ≤ W * (C * Real.sqrt ε) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.System
end
