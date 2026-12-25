module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Quad
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Green

/-! The comparison on one seam, arrival/side.md, (2)-(4). On every record the form of net
charge two has at most one positive eigenvalue, which bounds the square of a source by
the square of a volume window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle

open Filter MeasureTheory MvPolynomial
open Duration (Window window windowed two)
open Ratio.Trace (IsPair IsSeamPair Table Word leg leg_add leg_smul observe observe_leg read
  reflected side height read_C_mul)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The scalar inequality of one record. -/
theorem record_scalar {pp pq uq qq dd qd a c : ℝ} (hq : 0 ≤ qq) (h1 : pp * qq ≤ pq ^ 2)
    (hp : 0 ≤ pp) (h2 : dd * qq ≤ qd ^ 2) (h3 : |dd| ≤ c ^ 2 * qq) (h4 : |uq| ≤ a * qq) :
    0 ≤ pp * dd + 2 * a ^ 2 * (2 * qd ^ 2 - qq * dd) + 2 * c ^ 2 * (pq - uq) ^ 2 := by
  have h5 : qq * |dd| ≤ 2 * qd ^ 2 - qq * dd := by
    rcases abs_cases dd with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [sq_nonneg qd]
  have h6 : pp * |dd| ≤ 2 * a ^ 2 * (qq * |dd|) + 2 * c ^ 2 * (pq - uq) ^ 2 := by
    rcases hq.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at h3
      rw [le_antisymm h3 (abs_nonneg _)]
      simp only [mul_zero, zero_add]
      positivity
    · have h7 : pq ^ 2 ≤ 2 * (a * qq) ^ 2 + 2 * (pq - uq) ^ 2 := by
        have : uq ^ 2 ≤ (a * qq) ^ 2 := by
          rw [← sq_abs uq]
          exact pow_le_pow_left₀ (abs_nonneg _) h4 2
        nlinarith [sq_nonneg (pq - 2 * uq)]
      have h8 : pp * qq * |dd| ≤ (2 * (a * qq) ^ 2 + 2 * (pq - uq) ^ 2) * |dd| :=
        mul_le_mul_of_nonneg_right (h1.trans h7) (abs_nonneg _)
      have h9 : 2 * (pq - uq) ^ 2 * |dd| ≤ 2 * (pq - uq) ^ 2 * (c ^ 2 * qq) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      refine le_of_mul_le_mul_right ?_ h0
      nlinarith
  have h10 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 2 * a ^ 2)
  have h11 := mul_le_mul_of_nonneg_left (neg_abs_le dd) hp
  nlinarith

theorem word_square (f g : Window) (c : ℝ) :
    leg (c • g - f) * leg (c • g + f) = C (c ^ 2) * (leg g * leg g) - leg f * leg f := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ f, leg_add, leg_add, leg_smul, leg_smul, C_pow, C_neg, C_1]
  ring

theorem word_sum (f g : Window) (c : ℝ) :
    leg (c • g - f) * leg (c • g - f) + leg (c • g + f) * leg (c • g + f) =
      C (2 * c ^ 2) * (leg g * leg g) + C 2 * (leg f * leg f) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ f, leg_add, leg_add, leg_smul, leg_smul, C_mul, C_pow,
    C_neg, C_1, show (C 2 : Word) = 2 from map_ofNat C 2]
  ring

variable {S : Set Site} {A : Table} {p q u d : Window} {a c : ℝ}

theorem support_line {f g : Window} (hf : ↑f.support ⊆ S) (hg : ↑g.support ⊆ S) (c : ℝ) :
    ↑(c • g + f).support ⊆ S ∧ ↑(c • g - f).support ⊆ S := by
  classical
  have h0 : ((c • g).support : Set Site) ⊆ S := fun x hx => hg (Finsupp.support_smul hx)
  constructor <;> intro x hx
  · rcases Finset.mem_union.mp (Finsupp.support_add (Finset.mem_coe.mp hx)) with h | h
    exacts [h0 h, hf h]
  · rcases Finset.mem_union.mp (Finsupp.support_sub (Finset.mem_coe.mp hx)) with h | h
    exacts [h0 h, hf h]

/-- The inequality of one record of net charge two. -/
theorem record (h : IsPair S A) (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : ∀ x, |u x| ≤ a * q x)
    (hd : ∀ x, |d x| ≤ c * q x) (hps : ↑p.support ⊆ S) (hqs : ↑q.support ⊆ S)
    (hus : ↑u.support ⊆ S) (hds : ↑d.support ⊆ S) :
    0 ≤ read A (leg p * leg p) * read A (leg d * leg d) +
      2 * a ^ 2 * (2 * read A (leg q * leg d) ^ 2 -
        read A (leg q * leg q) * read A (leg d * leg d)) +
      2 * c ^ 2 * read A (leg (p - u) * leg q) ^ 2 := by
  have hline {f : Window} {b : ℝ} (hf : ∀ x, |f x| ≤ b * q x) : 0 ≤ b • q + f ∧ 0 ≤ b • q - f :=
    ⟨fun x => by
      have := (abs_le.mp (hf x)).1
      simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      linarith, fun x => by
      have := (abs_le.mp (hf x)).2
      simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      linarith⟩
  have h1 : read A (leg p * leg p) * read A (leg q * leg q) ≤ read A (leg p * leg q) ^ 2 := by
    simpa only [sq (leg _)] using h.reverse p q hq hps hqs
  have h2 : read A (leg d * leg d) * read A (leg q * leg q) ≤ read A (leg q * leg d) ^ 2 := by
    simpa only [sq (leg _), mul_comm (leg q) (leg d)] using h.reverse d q hq hds hqs
  have h3 : |read A (leg d * leg d)| ≤ c ^ 2 * read A (leg q * leg q) := by
    obtain ⟨e1, e2⟩ := hline hd
    obtain ⟨s1, s2⟩ := support_line hds hqs c
    have k1 := h.nonneg _ _ e2 e1 s2 s1
    have k2 := add_nonneg (h.nonneg _ _ e2 e2 s2 s2) (h.nonneg _ _ e1 e1 s1 s1)
    rw [word_square, map_sub, read_C_mul] at k1
    rw [← map_add, word_sum, map_add, read_C_mul, read_C_mul] at k2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h4 : |read A (leg u * leg q)| ≤ a * read A (leg q * leg q) := by
    obtain ⟨e1, e2⟩ := hline hu
    obtain ⟨s1, s2⟩ := support_line hus hqs a
    have k1 := h.nonneg _ _ e1 hq s1 hqs
    have k2 := h.nonneg _ _ e2 hq s2 hqs
    rw [leg_add, leg_smul, add_mul, mul_assoc, map_add, read_C_mul] at k1
    rw [sub_eq_add_neg, ← neg_one_smul ℝ u, leg_add, leg_smul, leg_smul, add_mul, mul_assoc,
      mul_assoc, map_add, read_C_mul, read_C_mul] at k2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h5 : read A (leg (p - u) * leg q) = read A (leg p * leg q) - read A (leg u * leg q) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ u, leg_add, leg_smul, add_mul, mul_assoc, map_add,
      read_C_mul]
    ring
  rw [h5]
  exact record_scalar (h.nonneg q q hq hq hqs hqs) h1 (h.nonneg p p hp hp hps hps) h2 h3 h4

theorem sided_leg {k : Fin 3} {up : Bool} {m : ℤ} {f : Window}
    (hf : ↑f.support ⊆ side k up m) : Ratio.Trace.Sided k up m (leg f) := by
  rw [Ratio.Trace.Sided, leg, Finsupp.sum]
  refine Subalgebra.sum_mem _ fun x hx => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
  exact X_mem_supported.mpr (hf hx)

theorem sided_mul {k : Fin 3} {up : Bool} {m : ℤ} {F G : Word}
    (hF : Ratio.Trace.Sided k up m F) (hG : Ratio.Trace.Sided k up m G) :
    Ratio.Trace.Sided k up m (F * G) := Subalgebra.mul_mem _ hF hG

/-- The integral of the record inequality over the seam. -/
theorem seam_square {k : Fin 3} {up : Bool} {m : ℤ} {ω : ℕ → Measure Table}
    (h : IsSeamPair i j ν k up m ω) (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : ∀ x, |u x| ≤ a * q x)
    (hd : ∀ x, |d x| ≤ c * q x) (hps : ↑p.support ⊆ side k up m)
    (hqs : ↑q.support ⊆ side k up m) (hus : ↑u.support ⊆ side k up m)
    (hds : ↑d.support ⊆ side k up m) :
    0 ≤ reflected i j ν k (height up m) (leg p * leg p) (leg d * leg d) +
      2 * a ^ 2 * (2 * reflected i j ν k (height up m) (leg q * leg d) (leg q * leg d) -
        reflected i j ν k (height up m) (leg q * leg q) (leg d * leg d)) +
      2 * c ^ 2 * reflected i j ν k (height up m) (leg (p - u) * leg q) (leg (p - u) * leg q) := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : ℕ, p.support ∪ q.support ∪ u.support ∪ d.support ⊆ box r :=
    (Radial.tendsto_box.eventually_ge_atTop _).exists
  have hbox {f : Window} (hf : f.support ⊆ p.support ∪ q.support ∪ u.support ∪ d.support)
      (hs : ↑f.support ⊆ side k up m) : ↑f.support ⊆ side k up m ∩ box r :=
    fun x hx => ⟨hs hx, hr (hf hx)⟩
  have ep : p.support ⊆ p.support ∪ q.support ∪ u.support ∪ d.support := by
    intro x hx; simp [hx]
  have eq : q.support ⊆ p.support ∪ q.support ∪ u.support ∪ d.support := by
    intro x hx; simp only [Finset.mem_union]; exact .inl (.inl (.inr hx))
  have eu : u.support ⊆ p.support ∪ q.support ∪ u.support ∪ d.support := by
    intro x hx; simp only [Finset.mem_union]; exact .inl (.inr hx)
  have ed : d.support ⊆ p.support ∪ q.support ∪ u.support ∪ d.support := by
    intro x hx; simp only [Finset.mem_union]; exact .inr hx
  have hpu : ↑(p - u).support ⊆ side k up m := by
    have := (support_line (c := 1) hus hps).2
    rwa [one_smul] at this
  have w1 := sided_mul (sided_leg hps) (sided_leg hps)
  have w2 := sided_mul (sided_leg hds) (sided_leg hds)
  have w3 := sided_mul (sided_leg hqs) (sided_leg hds)
  have w4 := sided_mul (sided_leg hqs) (sided_leg hqs)
  have w5 := sided_mul (sided_leg hpu) (sided_leg hqs)
  have hlim := ((h.glue _ _ w1 w2).add (((h.glue _ _ w3 w3).const_mul 2 |>.sub
    (h.glue _ _ w4 w2)).const_mul (2 * a ^ 2))).add ((h.glue _ _ w5 w5).const_mul (2 * c ^ 2))
  refine ge_of_tendsto hlim ?_
  filter_upwards [h.pair r, h.square _ w1, h.square _ w2, h.square _ w3, h.square _ w4,
    h.square _ w5] with L hL m1 m2 m3 m4 m5
  have i1 := m1.integrable_mul m2
  have i2 := m3.integrable_mul m3
  have i3 := m4.integrable_mul m2
  have i4 := m5.integrable_mul m5
  simp only [Pi.mul_def] at i1 i2 i3 i4
  have k1 : Integrable (fun A => 2 * a ^ 2 * (2 * (read A (leg q * leg d) *
      read A (leg q * leg d)) - read A (leg q * leg q) * read A (leg d * leg d))) (ω L) :=
    ((i2.const_mul 2).sub i3).const_mul _
  have k2 : Integrable (fun A => read A (leg p * leg p) * read A (leg d * leg d) +
      2 * a ^ 2 * (2 * (read A (leg q * leg d) * read A (leg q * leg d)) -
        read A (leg q * leg q) * read A (leg d * leg d))) (ω L) := i1.add k1
  rw [← integral_const_mul, ← integral_sub (i2.const_mul 2) i3, ← integral_const_mul,
    ← integral_const_mul, ← integral_add i1 k1, ← integral_add k2 (i4.const_mul _)]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hL] with A hA
  have := record hA hp hq hu hd (hbox ep hps) (hbox eq hqs) (hbox eu hus) (hbox ed hds)
  simp only [sq] at this ⊢
  exact this

/-- The reflected pairing of two products of two windows. -/
theorem reflected_two (k : Fin 3) (m : ℤ) (f g f' g' : Window) :
    reflected i j ν k m (leg f * leg g) (leg f' * leg g') =
      windowed i j ν {f, g} {Fourth.reflect (.axis k) m f', Fourth.reflect (.axis k) m g'} := by
  rw [windowed, Ratio.re_integral (continuous_four _ _ _ _), reflected]
  have hw (w : Window) (σ : SpinConfiguration N) :
      window i j w (σ ∘ (Normal.axis k).mirror m) = window i j (Fourth.reflect (.axis k) m w) σ := by
    simp only [window_field, Fourth.field_reflect]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp [Duration.spread, observe_leg, hw]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle
end
