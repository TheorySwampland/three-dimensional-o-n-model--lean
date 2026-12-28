module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Threshold

/-! Decay with two powers of the magnetic dimension for centered neutral
words and for charge-two words. A reflected word can have arbitrarily many
spectator labels. Its spectral measure may be continuous. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity.Word

open Critical Critical.Interaction Filter MeasureTheory Collision
open scoped Topology

/-- Choose a neutral orientation or the orientation with two excess
negative labels inside. Conjugation of both words reverses this choice. -/
structure Probe where
  m : ℕ
  n : ℕ
  windows : Windows m n
  pos : List (Fin m)
  neg : List (Fin m)
  left : List (Fin n)
  right : List (Fin n)
  balance : (neg.length = pos.length ∧ left.length = right.length) ∨
    (neg.length = pos.length + 2 ∧ left.length = right.length + 2)

namespace Probe

variable (P : Probe) {μ : FieldLaw 2} {Δ : ℝ}

def centered (F : Stable.Data (Fin P.m ⊕ Fin P.n)) : ℝ :=
  (F (P.pos.map Sum.inl ++ P.left.map Sum.inr)
    (P.neg.map Sum.inl ++ P.right.map Sum.inr)).re -
  (F (P.pos.map Sum.inl) (P.neg.map Sum.inl)).re *
    (F (P.left.map Sum.inr) (P.right.map Sum.inr)).re

def reading (μ : FieldLaw 2) (Δ r : ℝ) : ℝ :=
  P.centered (P.windows.values μ Δ r)

theorem decay (h : Estimates μ) (hs : Scales μ Δ) (hd : 0 ≤ Δ) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1/2 → P.reading μ Δ r ≤ C * r ^ (2 * Δ) := by
  obtain ⟨C,hc,hb⟩ := P.windows.pair_bound h hs
  let B : ℝ := P.pos.length * P.right.length * C * price C (P.pos.length-1+P.left.length)
  let Z := price C (P.pos.length+P.left.length)
  refine ⟨max B Z, ?_⟩
  intro r hr hu
  have ht := Real.rpow_pos_of_pos hr Δ
  have ht' := Real.rpow_le_one hr.le (show r ≤ 1 by linarith) hd
  have hf : Stable.Result (P.windows.values μ Δ r) :=
    h.result (P.windows.label r) (Windows.unit_nonneg hr Δ)
  rw [two_mul, Real.rpow_add hr, ← sq]
  rcases P.balance with ⟨he,ha⟩ | ⟨he,_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left B Z) (sq_nonneg _))
    exact connected hf (hb r hr hu) hc ht ht' P.pos P.neg P.left P.right he
      (h.bound (P.windows.label r) (Windows.unit_nonneg hr Δ) _ _ _ _
        (by simpa only [List.length_map] using ha))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right B Z) (sq_nonneg _))
    unfold reading centered
    exact (sub_le_self _ (mul_nonneg (hf.nonneg _ _) (hf.nonneg _ _))).trans
      (surplus hf (hb r hr hu) hc ht ht' P.pos P.neg P.left P.right he)

/-- A diagonal spectral reading of this centered word, possibly
restricted by an internal or spatial projection. -/
def Reads (μ : FieldLaw 2) (Δ : ℝ) (ν : Measure (ℝ × ℕ)) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), Integrable (fun x => r ^ x.1) ν ∧
    (∫ x, r ^ x.1 ∂ν) ≤ P.reading μ Δ r

theorem floor (h : Estimates μ) (hs : Scales μ Δ) (hd : 0 ≤ Δ)
    {ν : Measure (ℝ × ℕ)} (hr : P.Reads μ Δ ν) :
    ∀ᵐ x ∂ν, 2 * Δ ≤ x.1 := by
  obtain ⟨C,hC⟩ := P.decay h hs hd
  apply threshold_of_power (C := C)
  filter_upwards [hr, self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with r hread hpos hu
  exact ⟨hread.1, hread.2.trans (hC r hpos hu.le)⟩

end Probe

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity.Word
