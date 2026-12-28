module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Word

/-! A finite measure on labelled bridge words. Masks may depend
on the entire spatial word. All sums below are over the original,
countable set of full words. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open scoped ENNReal Classical

structure Table (N : ℕ) where
  value : Leg N → ℝ≥0∞
  finite : (∑' u, value u) ≠ ⊤

namespace Table

variable {N : ℕ} {P Q : Leg N → Prop}

@[expose] noncomputable def raw (W : Table N) (P : Leg N → Prop) :=
  ∑' u, if P u then W.value u else 0

@[expose] noncomputable def read (W : Table N) (P : Leg N → Prop) :=
  (W.raw P).toReal

theorem raw_finite (W : Table N) (P : Leg N → Prop) : W.raw P ≠ ⊤ :=
  ne_of_lt ((tsum_le_tsum (g := W.value) (fun u => by split <;> simp)).trans_lt
    (lt_top_iff_ne_top.mpr W.finite))

theorem read_nonneg (W : Table N) (P : Leg N → Prop) : 0 ≤ W.read P :=
  ENNReal.toReal_nonneg

theorem read_le (W : Table N) (h : ∀ u, P u → Q u) : W.read P ≤ W.read Q := by
  apply ENNReal.toReal_mono (W.raw_finite Q)
  refine tsum_le_tsum fun u => ?_
  split
  · rename_i hu
    rw [ite_eq_left (h u hu)]
  · exact zero_le

@[expose] noncomputable def jointRaw (W T : Table N) (F : Leg N → Leg N → Prop) :=
  ∑' u, ∑' v, if F u v then W.value u * T.value v else 0

@[expose] noncomputable def joint (W T : Table N) (F : Leg N → Leg N → Prop) :=
  (W.jointRaw T F).toReal

variable {F G : Leg N → Leg N → Prop}

theorem joint_finite (W T : Table N) (F : Leg N → Leg N → Prop) :
    W.jointRaw T F ≠ ⊤ := by
  refine ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.mul_lt_top
    (lt_top_iff_ne_top.mpr W.finite) (lt_top_iff_ne_top.mpr T.finite)))
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun u => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun v => by split <;> simp

theorem joint_nonneg (W T : Table N) (F : Leg N → Leg N → Prop) : 0 ≤ W.joint T F :=
  ENNReal.toReal_nonneg

theorem joint_le (W T : Table N) (h : ∀ u v, F u v → G u v) : W.joint T F ≤ W.joint T G := by
  apply ENNReal.toReal_mono (W.joint_finite T G)
  refine tsum_le_tsum fun u => tsum_le_tsum fun v => ?_
  split
  · rename_i huv
    rw [ite_eq_left (h u v huv)]
  · exact zero_le

theorem product (W T : Table N) (P Q : Leg N → Prop) :
    W.joint T (fun u v => P u ∧ Q v) = W.read P * T.read Q := by
  rw [joint,read,read,← ENNReal.toReal_mul,raw,raw,← ENNReal.tsum_mul_right]
  apply congrArg ENNReal.toReal
  refine tsum_congr fun u => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun v => by by_cases h : P u <;> simp [h, mul_ite]

theorem swap (W T : Table N) (F : Leg N → Leg N → Prop) :
    W.joint T F = T.joint W (fun v u => F u v) := by
  rw [joint,joint,jointRaw,jointRaw,tsum_comm]
  exact congrArg ENNReal.toReal
    (tsum_congr fun v => tsum_congr fun u => by rw [mul_comm])

theorem cover (W T : Table N) {H : Leg N → Leg N → Prop}
    (h : ∀ u v, F u v → G u v ∨ H u v) :
    W.joint T F ≤ W.joint T G + W.joint T H := by
  rw [joint,joint,joint,← ENNReal.toReal_add (W.joint_finite T G) (W.joint_finite T H)]
  apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨W.joint_finite T G,W.joint_finite T H⟩)
  unfold jointRaw
  rw [← tsum_add]
  refine tsum_le_tsum fun u => ?_
  rw [← tsum_add]
  refine tsum_le_tsum fun v => ?_
  split
  · rename_i huv
    rcases h u v huv with hg | hh
    · rw [ite_eq_left hg]
      exact le_add_of_nonneg_right zero_le
    rw [ite_eq_left hh]
    exact le_add_of_nonneg_left zero_le
  exact zero_le

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
