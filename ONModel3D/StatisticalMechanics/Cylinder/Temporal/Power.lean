module

public import ONModel3D.StatisticalMechanics.Cylinder.Temporal.Moment
public import ONModel3D.StatisticalMechanics.Cylinder.Sum.Power
import Mathlib.Tactic

/-! Exact second moments for an arbitrary retained set of temporal
frequencies. The unused terms form the orthogonal error, even when
the end of the frequency interval is a self-opposite residue. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Temporal

open Filter MeasureTheory
open Shape (Box Frequency fundamental residue phase reading widths)
open Mehler (Label)
open Reading (Pair Full)
open scoped ComplexConjugate Topology InnerProductSpace
variable {N L : ℕ+} {S : Finset Label} {r R M : ℕ} [NeZero M] {β ρ m A δ t : ℝ}
open Shape (mode ensemble spectrum)
open Excess (lower)

private theorem sum_norm_sq {Ω ι : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] [CompactSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (s : Finset ι) (f : ι → Ω → ℂ) (hc : ∀ i, Continuous (f i))
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (∫ x, f i x * conj (f j x) ∂μ) = 0) :
    (∫ x, ‖∑ i ∈ s, f i x‖^2 ∂μ) = ∑ i ∈ s, ∫ x, ‖f i x‖^2 ∂μ := by
  classical
  have hi (i j) : Integrable (fun x => f i x * conj (f j x)) μ :=
    ((hc i).mul (hc j).star).integrable_of_hasCompactSupport (.of_compactSpace _)
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,← integral_complex_ofReal,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
    map_sum,Finset.sum_mul_sum]
  rw [integral_finsetSum]
  case hf =>
    intro i _
    exact integrable_finsetSum _ (fun j _ => hi i j)
  refine Finset.sum_congr rfl fun i h => ?_
  rw [integral_finsetSum]
  case hf => exact fun j _ => hi i j
  exact Finset.sum_eq_single_of_mem i h fun j hj hji => ho i h j hj (Ne.symm hji)

def indices (N : ℕ+) (S : Finset Label) (B : Finset ℤ) : Finset (Fin N × Slot S × ℤ) :=
  Finset.univ ×ˢ (Finset.univ ×ˢ B)

def component (m A : ℝ) (r : ℕ) (c : Full N S) (a : Fin N × Slot S × ℤ)
    (σ : Box L M → Spin N) := term m A r c a.1 a.2.1 a.2.2 σ

theorem decompose (m A : ℝ) (r : ℕ) (c : Full N S) (B : Finset ℤ)
    (σ : Box L M → Spin N) :
    packet m A r c B σ = ∑ a ∈ indices N S B, component m A r c a σ := by
  simp only [packet,indices,Finset.sum_product,component]

theorem packet_mean (h : Fits L S) {B : Finset ℤ} (hB : B ⊆ times L M)
    (β ρ m A t : ℝ) (r : ℕ) (c : Full N S) :
    (∫ σ, packet m A r c B σ ∂ensemble N L β ρ m M t) = 0 := by
  simp_rw [decompose]
  rw [integral_finsetSum]
  case hf =>
    exact fun a _ => (continuous_term m A r c a.1 a.2.1 a.2.2).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  refine Finset.sum_eq_zero fun a ha => ?_
  exact term_mean h (hB (Finset.mem_product.mp (Finset.mem_product.mp ha).2).2)
    β ρ m A t r c a.1 a.2.1

theorem packet_square (h : Fits L S) {B : Finset ℤ} (hB : B ⊆ times L M)
    (β A δ : ℝ) (hρ : 0 < ρ) (hm : 0 < m) (r : ℕ) (c : Full N S) :
    (∫ σ, ‖packet m A r c B σ‖^2 ∂ensemble N L β ρ m M (lower δ L)) =
      power β ρ m A δ r M c L B := by
  simp_rw [decompose]
  have hi {a : Fin N × Slot S × ℤ} (ha : a ∈ indices N S B) : a.2.2 ∈ times L M :=
    hB (Finset.mem_product.mp (Finset.mem_product.mp ha).2).2
  rw [sum_norm_sq (indices N S B) (component (L := L) (M := M) m A r c)
    (fun a => continuous_term _ _ _ _ _ _ _)
    (fun a ha b hb hn => term_off h (hi ha) (hi hb) (i := a.1) (k := b.1)
      (v := a.2.1) (w := b.2.1) hn β ρ m A _ r c)]
  simp only [indices,Finset.sum_product,power,component]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun j hj => term_square h (hB hj) β A δ hρ hm r c i v

theorem packet_sub (m A : ℝ) (r : ℕ) (c : Full N S) {B D : Finset ℤ} (hB : B ⊆ D)
    (σ : Box L M → Spin N) :
    packet m A r c D σ - packet m A r c B σ = packet m A r c (D \ B) σ := by
  simp only [packet,← Finset.sum_sub_distrib,Finset.sum_sdiff_eq_sub hB]

theorem power_sub (β ρ m A δ : ℝ) (r M : ℕ) [NeZero M] (c : Full N S)
    (L : ℕ+) {B D : Finset ℤ} (hB : B ⊆ D) :
    power β ρ m A δ r M c L D - power β ρ m A δ r M c L B =
      power β ρ m A δ r M c L (D \ B) := by
  simp only [power,← Finset.sum_sub_distrib,Finset.sum_sdiff_eq_sub hB]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Temporal
end
