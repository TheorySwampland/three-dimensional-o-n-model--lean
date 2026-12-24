module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Tile
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Joint

/-! The largest time in a cell of a tiling of an intact block. Its high moment on
the complete path is at most the high moment of one cell, summed over the cells,
so it is linear in the leg from the start to the block and has the power of the
time unit of the cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory
open Bridge Bridge.Chain Bridge.Chain.Adaptive Relative
open Bridge.Marked (stay)
open Bridge.Prediction (observedSites mem_observedSites)
open Relative.Probe (points_in)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (betaChi_pos)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- The largest time in a cell of the tiling with corner o, cells of side 2^i, 2^n cells a side. -/
def cellMax {Λ : Finset Site} (o : Site) (i n : ℕ) : Reading ↥Λ :=
  fun s => (tiles n).sup fun g => ENNReal.ofReal (stay (observedSites Λ (tile o i g)) s)

theorem measurable_cellMax {Λ : Finset Site} (o : Site) (i n : ℕ) :
    Measurable (cellMax (Λ := Λ) o i n) := by
  have he : cellMax (Λ := Λ) o i n =
      (tiles n).sup fun g => fun s => ENNReal.ofReal (stay (observedSites Λ (tile o i g)) s) := by
    funext s
    rw [Finset.sup_apply]
    rfl
  rw [he]
  refine Finset.sup_induction (p := Measurable) measurable_const (fun f hf h hh => hf.sup hh)
    fun g _ => ?_
  unfold stay
  fun_prop

theorem tile_index_eq {o y : Site} {i : ℕ} {g : Fin 3 → ℤ} (hy : y ∈ tile o i g) :
    tileIndex o i y = g := by
  rw [tile,mem_block_iff] at hy
  funext k
  have hL : (0:ℤ) < 2^i := by positivity
  obtain ⟨h₁,h₂⟩ := hy k
  simp only [tileIndex]
  refine le_antisymm ?_ ?_
  · have : (y k - o k) / 2^i < g k + 1 := by
      rw [Int.ediv_lt_iff_lt_mul hL]; linarith
    omega
  · rw [Int.le_ediv_iff_mul_le hL]; linarith

/-- The cells of the tiling of a block are disjoint parts of the block. -/
theorem cells_sum {Λ : Finset Site} {o : Site} {i n : ℕ} {D : Finset ↥Λ}
    (hD : points D = block o (i+n)) (F : ↥Λ → ℝ) (hF : 0 ≤ F) :
    ∑ g ∈ tiles n, ∑ x ∈ observedSites Λ (tile o i g), F x ≤ ∑ x ∈ D, F x := by
  classical
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hF _
    intro x hx
    obtain ⟨g,hg,hx⟩ := Finset.mem_biUnion.mp hx
    have h₁ := tile_sub hg ((mem_observedSites _ _ _).mp hx)
    rw [← hD] at h₁
    exact (points_in D).mp h₁
  · intro g _ g' _ hgg'
    refine Finset.disjoint_left.mpr fun x hx hx' => hgg' ?_
    rw [← tile_index_eq ((mem_observedSites _ _ _).mp hx),
      ← tile_index_eq ((mem_observedSites _ _ _).mp hx')]

/-- The high moment of the largest cell on the complete path to an intact block. -/
theorem cell_moment (hν : IsFreeBoundaryState betaChi ν) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 3)
    (K : ℕ) : ∃ (m : ℕ) (C : ℝ), K ≤ m ∧ 2 ≤ m ∧ 3 < (3-ρ)*m ∧ 0 < C ∧
      ∀ {Λ : Finset Site} {q : ↥Λ → ℝ} {D : Finset ↥Λ} {o : Site} {i n : ℕ}
        {σ τ : ↥Λ → ℝ≥0∞}, (0:Site) ∈ Λ → 0 ≤ q → q ≤ 1 → Pristine ν q D →
        points D = block o (i+n) → (∀ b, b ∉ D → τ b = 0) →
        final (freeGraph betaChi_pos.le Λ) σ [] τ (fun s => cellMax o i n s ^ m) q ≤
          ∑ a, σ a * ((∑ b, τ b) * ENNReal.ofReal (C * scale ν ρ m i *
            ∑ x ∈ D, response (freeGraph betaChi_pos.le Λ) q a x)) := by
  obtain ⟨m,C,hK,hm,hm',hC,hs⟩ := sparse hν hρ hρ' K
  refine ⟨m,C,hK,hm,hm',hC,?_⟩
  intro Λ q D o i n σ τ h0 hq hq1 hpr hD hτ
  set G := freeGraph betaChi_pos.le Λ
  have hsc := scale_pos hν ρ m i
  have hms (g : Fin 3 → ℤ) : Measurable fun r : ↥Λ → ℝ =>
      ENNReal.ofReal (stay (observedSites Λ (tile o i g)) r ^ m) := by
    unfold stay; fun_prop
  rw [final_law G ((measurable_cellMax o i n).pow_const m)]
  refine Finset.sum_le_sum fun a _ => mul_le_mul' le_rfl ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases hb : b ∈ D
  · refine mul_le_mul' le_rfl ?_
    calc ∫⁻ t, cellMax o i n (t 0) ^ m ∂Marked.law G q a b
        ≤ ∫⁻ t, ∑ g ∈ tiles n, ENNReal.ofReal (stay (observedSites Λ (tile o i g)) (t 0) ^ m)
            ∂Marked.law G q a b := by
          refine lintegral_mono_ae ?_
          filter_upwards [Marked.law_bound G a b hq] with t ht
          refine (sup_pow_le _ (by omega)).trans (Finset.sum_le_sum fun g _ => ?_)
          have hst : 0 ≤ stay (observedSites Λ (tile o i g)) (t 0) := Finset.sum_nonneg fun y _ => by
            have h1 : t 0 y ≤ q y := ht.2 y
            have h2 : q y ≤ 1 := hq1 y
            linarith
          rw [ENNReal.ofReal_pow hst]
      _ = ∑ g ∈ tiles n, Marked.total G q a b
            (fun r => ENNReal.ofReal (stay (observedSites Λ (tile o i g)) r ^ m)) := by
          rw [lintegral_finsetSum (f := fun g (t : History ↥Λ) =>
            ENNReal.ofReal (stay (observedSites Λ (tile o i g)) (t 0) ^ m)) _
            fun g _ => (hms g).comp (measurable_pi_apply 0)]
          exact Finset.sum_congr rfl fun g _ => (Marked.law_total G q a b (hms g)).symm
      _ ≤ ∑ g ∈ tiles n, ENNReal.ofReal (C * scale ν ρ m i *
            ∑ x ∈ observedSites Λ (tile o i g), response G q a x) :=
          Finset.sum_le_sum fun g hg => hs h0 hq hq1 hpr hD (tile_sub hg) a b hb
      _ = ENNReal.ofReal (C * scale ν ρ m i *
            ∑ g ∈ tiles n, ∑ x ∈ observedSites Λ (tile o i g), response G q a x) := by
          rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg fun g _ => mul_nonneg (by positivity)
            (Finset.sum_nonneg fun x _ => response_nonneg ..)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (cells_sum hD _ fun x => response_nonneg ..) (by positivity))
  · rw [hτ b hb,zero_mul,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
