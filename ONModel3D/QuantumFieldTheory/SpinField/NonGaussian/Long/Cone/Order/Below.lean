module

public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! The order of extended nonnegative sequences up to errors which vanish along a filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open Filter
open scoped ENNReal Topology
variable {ι : Type*} {𝒰 : Filter ι} {a b c d : ι → ℝ≥0∞} {C : ℝ≥0∞}

/-- The sequence a is at most b up to a vanishing error. -/
def Below (𝒰 : Filter ι) (a b : ι → ℝ≥0∞) : Prop :=
  ∀ ε : ℝ≥0∞, ε ≠ 0 → ∀ᶠ i in 𝒰, a i ≤ b i + ε

theorem Below.of_le (h : ∀ᶠ i in 𝒰, a i ≤ b i) : Below 𝒰 a b :=
  fun _ _ => h.mono fun _ hi => hi.trans le_self_add

theorem Below.refl (a : ι → ℝ≥0∞) : Below 𝒰 a a := .of_le (.of_forall fun _ => le_rfl)

theorem Below.trans (h : Below 𝒰 a b) (k : Below 𝒰 b c) : Below 𝒰 a c := by
  intro ε hε
  have hh : ε/2 ≠ 0 := (ENNReal.half_pos hε).ne'
  filter_upwards [h _ hh,k _ hh] with i h₁ h₂
  calc a i ≤ c i + ε/2 + ε/2 := h₁.trans (add_le_add_left h₂ _)
    _ = c i + ε := by rw [add_assoc,ENNReal.add_halves]

theorem Below.add (h : Below 𝒰 a b) (k : Below 𝒰 c d) :
    Below 𝒰 (fun i => a i + c i) (fun i => b i + d i) := by
  intro ε hε
  have hh : ε/2 ≠ 0 := (ENNReal.half_pos hε).ne'
  filter_upwards [h _ hh,k _ hh] with i h₁ h₂
  calc a i + c i ≤ (b i + ε/2) + (d i + ε/2) := add_le_add h₁ h₂
    _ = b i + d i + ε := by rw [add_add_add_comm,ENNReal.add_halves]

theorem Below.const_mul (hC : C ≠ ⊤) (h : Below 𝒰 a b) :
    Below 𝒰 (fun i => C * a i) (fun i => C * b i) := by
  intro ε hε
  have hh : ε/(C+1) ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hε,ENNReal.add_ne_top.mpr ⟨hC,ENNReal.one_ne_top⟩⟩
  filter_upwards [h _ hh] with i hi
  calc C * a i ≤ C * (b i + ε/(C+1)) := mul_le_mul_right hi _
    _ = C * b i + C * (ε/(C+1)) := mul_add ..
    _ ≤ C * b i + ε := by
      gcongr
      calc C * (ε/(C+1)) ≤ (C+1) * (ε/(C+1)) := by gcongr; exact le_self_add
        _ = ε := ENNReal.mul_div_cancel (by simp) (ENNReal.add_ne_top.mpr ⟨hC,ENNReal.one_ne_top⟩)

theorem Below.sum {K : Type*} (T : Finset K) {a b : K → ι → ℝ≥0∞}
    (h : ∀ k ∈ T, Below 𝒰 (a k) (b k)) :
    Below 𝒰 (fun i => ∑ k ∈ T, a k i) (fun i => ∑ k ∈ T, b k i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Below.refl (𝒰 := 𝒰) fun _ => 0
  | insert k T hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k T)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- It is enough to allow every positive constant. -/
theorem Below.of_forall (h : ∀ ε : ℝ≥0∞, ε ≠ 0 → ε ≠ ⊤ → Below 𝒰 a fun i => b i + ε) :
    Below 𝒰 a b := by
  intro ε hε
  have hh : ε/2 ≠ 0 := (ENNReal.half_pos hε).ne'
  have hm : min (ε/2) 1 ≠ 0 := (lt_min (pos_iff_ne_zero.mpr hh) one_pos).ne'
  filter_upwards [h _ hm (min_lt_of_right_lt ENNReal.one_lt_top).ne _ hh] with i hi
  calc a i ≤ b i + min (ε/2) 1 + ε/2 := hi
    _ ≤ b i + ε/2 + ε/2 := by gcongr; exact min_le_left _ _
    _ = b i + ε := by rw [add_assoc,ENNReal.add_halves]

/-- An arbitrarily small multiple of a bounded sequence may be dropped. -/
theorem Below.absorb (hC : C ≠ ⊤) (hc : ∀ᶠ i in 𝒰, c i ≤ C)
    (h : ∀ ε : ℝ≥0∞, ε ≠ 0 → ε ≠ ⊤ → Below 𝒰 a fun i => b i + ε * c i) : Below 𝒰 a b := by
  refine .of_forall fun ε hε ht => ?_
  have hd : C + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hC,ENNReal.one_ne_top⟩
  refine (h (ε/(C+1)) (ENNReal.div_ne_zero.mpr ⟨hε,hd⟩)
    (ENNReal.div_ne_top ht (by simp))).trans (.of_le ?_)
  filter_upwards [hc] with i hi
  refine add_le_add_right ?_ _
  calc ε/(C+1) * c i ≤ ε/(C+1) * (C+1) := by gcongr; exact hi.trans le_self_add
    _ = ε := ENNReal.div_mul_cancel (by simp) hd

/-- A vanishing summand may be dropped. -/
theorem Below.drop (h : ∀ᶠ i in 𝒰, a i ≤ b i + c i) (hc : Below 𝒰 c fun _ => 0) : Below 𝒰 a b := by
  intro ε hε
  filter_upwards [h,hc ε hε] with i h₁ h₂
  rw [zero_add] at h₂
  exact h₁.trans (add_le_add_right h₂ _)

theorem Below.zero_mul (hC : C ≠ ⊤) (h : Below 𝒰 a fun _ => 0) :
    Below 𝒰 (fun i => C * a i) fun _ => 0 := by
  simpa only [mul_zero] using h.const_mul hC

theorem Below.zero_add (h : Below 𝒰 a fun _ => 0) (k : Below 𝒰 b fun _ => 0) :
    Below 𝒰 (fun i => a i + b i) fun _ => 0 := by
  simpa only [add_zero] using h.add k

theorem below_zero : Below 𝒰 a (fun _ => 0) ↔ Tendsto a 𝒰 (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  refine ⟨fun h ε hε => ?_,fun h ε hε => ?_⟩
  · simpa only [zero_add] using h ε hε.ne'
  · simpa only [zero_add] using h ε (pos_iff_ne_zero.mpr hε)

/-- Limits in the right order put the sequences in the same order. -/
theorem Below.of_tendsto {A B : ℝ≥0∞} (ha : Tendsto a 𝒰 (𝓝 A)) (hb : Tendsto b 𝒰 (𝓝 B))
    (hA : A ≠ ⊤) (hB : B ≠ ⊤) (h : A ≤ B) : Below 𝒰 a b := by
  intro ε hε
  have hh := ENNReal.half_pos hε
  filter_upwards [(ENNReal.tendsto_nhds hA).mp ha _ hh,(ENNReal.tendsto_nhds hB).mp hb _ hh]
    with i h₁ h₂
  calc a i ≤ A + ε/2 := h₁.2
    _ ≤ B + ε/2 := add_le_add_left h _
    _ ≤ b i + ε/2 + ε/2 := add_le_add_left (tsub_le_iff_right.mp h₂.1) _
    _ = b i + ε := by rw [add_assoc,ENNReal.add_halves]

/-- Two sequences below each other have the same finite limits. -/
theorem Below.tendsto {L : ℝ≥0∞} (hL : L ≠ ⊤) (h : Below 𝒰 a b) (k : Below 𝒰 b a)
    (hb : Tendsto b 𝒰 (𝓝 L)) : Tendsto a 𝒰 (𝓝 L) := by
  rw [ENNReal.tendsto_nhds hL] at hb ⊢
  intro ε hε
  have hh := ENNReal.half_pos hε.ne'
  filter_upwards [h _ hh.ne',k _ hh.ne',hb _ hh] with i h₁ h₂ h₃
  refine ⟨?_,?_⟩
  · rw [← ENNReal.add_halves ε,← tsub_tsub]
    exact tsub_le_iff_right.mpr (h₃.1.trans h₂)
  · calc a i ≤ L + ε/2 + ε/2 := h₁.trans (add_le_add_left h₃.2 _)
      _ = L + ε := by rw [add_assoc,ENNReal.add_halves]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
