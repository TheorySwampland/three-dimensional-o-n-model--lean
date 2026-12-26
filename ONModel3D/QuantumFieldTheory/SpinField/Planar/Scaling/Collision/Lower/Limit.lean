module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Edge

/-! Pass to a simultaneous cluster of the two tables. Vanishing of
both short edges gives the first neutral identity. With a charge cap
and the second entry, every cluster also satisfies the lowering law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Edges

open Filter
open Stable (Data)
open Descent (Surface entry row rate)
open scoped Topology

variable {ι : Type*} {L : Filter ι} {F G : ι → Data Bool} {g : ℝ}

private theorem limit (he : Edges L F G g) {U : Ultrafilter ι} (hU : (U : Filter ι) ≤ L) :
    ∃ A B : Data Bool, Surface A B ∧
      (∀ p n, Tendsto (fun t => (F t p n).re) U (𝓝 (A p n).re)) ∧
      A [false] [false] = 0 ∧ B [false] [false] = 0 ∧
      entry A 1 0 0 1 = 1 ∧ entry A 0 1 1 0 = 1 := by
  obtain ⟨A, B, hs, hA, hB⟩ := Surface.cluster U (he.surface.filter_mono hU)
    (fun i j => ⟨outerEdge g i j + 1,
      ((he.direct i j).mono_left hU).eventually_le_const (lt_add_one _)⟩)
    (fun i j => ⟨innerEdge i j + 1,
      ((he.reverse i j).mono_left hU).eventually_le_const (lt_add_one _)⟩)
  have ha (p n) : Tendsto (fun t => (F t p n).re) U (𝓝 (A p n).re) :=
    (Complex.continuous_re.tendsto _).comp (hA p n)
  have hd (i j) : (A [i] [j]).re = outerEdge g i j :=
    tendsto_nhds_unique (ha _ _) ((he.direct i j).mono_left hU)
  have hb : (B [false] [false]).re = innerEdge false false :=
    tendsto_nhds_unique ((Complex.continuous_re.tendsto _).comp (hB [false] [false]))
      ((he.reverse false false).mono_left hU)
  refine ⟨A, B, hs, ha, ?_, ?_, hd true false, hd false true⟩
  · rw [hs.direct.symmetric.real, hd]
    exact Complex.ofReal_zero
  · rw [hs.reverse.symmetric.real, hb]
    exact Complex.ofReal_zero

theorem first (he : Edges L F G g) :
    Tendsto (fun t => entry (F t) 1 1 1 1) L (𝓝 1) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  obtain ⟨A, B, hs, ht, ha, hb, hu, hv⟩ := he.limit hU
  have h₁ : entry A 1 1 1 1 = 1 := by
    apply le_antisymm
    · simpa only [hu, hv, one_mul, Descent.error, ha, Complex.zero_re, mul_zero,
        zero_mul, add_zero] using hs.upper 1 1
    · simpa only [hu, hv, one_mul, Descent.error, hb, Complex.zero_re, mul_zero,
        zero_mul, add_zero] using hs.lower 1 1
  rw [← h₁]
  exact ht _ _

theorem square (he : Edges L F G g) {d : ℕ} (hd : 0 < d)
    (hz : ∀ p n, d < p.count true → Tendsto (fun t => (F t p n).re) L (𝓝 0))
    (h₂ : Tendsto (fun t => entry (F t) 2 0 0 2) L (𝓝 (2 * (1 - (d : ℝ)⁻¹))))
    {j : ℕ} (hj : j < d) :
    Tendsto (fun t => entry (F t) (j+1) 1 (j+1) 1 -
      2 * rate d (j+1) * entry (F t) (j+1) 0 j 1 +
      rate d (j+1) ^ 2 * entry (F t) j 0 j 0) L (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  obtain ⟨A, B, hs, ht, ha, hb, hu, _⟩ := he.limit hU
  have hl (p n : List Bool) (hp : d < p.count true) : A p n = 0 := by
    rw [hs.direct.symmetric.real, tendsto_nhds_unique (ht p n) ((hz p n hp).mono_left hU),
      Complex.ofReal_zero]
  have hm := hs.model hd hl ha hb hu
    (tendsto_nhds_unique (ht (row 2 0) (row 0 2)) (h₂.mono_left hU))
  rw [← hm.square hj]
  exact ((ht (row (j+1) 1) (row (j+1) 1)).sub
    ((ht (row (j+1) 0) (row j 1)).const_mul (2 * rate d (j+1)))).add
      ((ht (row j 0) (row j 0)).const_mul (rate d (j+1) ^ 2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Edges
