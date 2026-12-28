module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Fixed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! The single scalar expansion supplied to the sparse comparison.
The zero degree and the dual estimates are tested on the local
records. There is no moment hypothesis on a separation defect. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield

open Finset Filter PowerSeries Real
open Meet.Sparse
open scoped Classical

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {H : ι → History}
    {v : ∀ s, Fixed.Axis (H s)} {B : ℕ}

structure Neighborhood (l : Filter ι) (a : ι → ℝ) (H : ι → History)
    (v : ∀ s, Fixed.Axis (H s)) (B : ℕ) : Prop where
  length : ∀ᶠ s in l, ((H s).length : ℝ) ≤ Meet.window a s ^ B
  mass : ∀ᶠ s in l, (∑ x ∈ (H s).law.atoms, (H s).law.p x ≤ 1) ∧
    (∑ x ∈ (H s).law.atoms, (H s).law.q x ≤ 1)
  law : ∀ᶠ s in l, ∀ i < (H s).length,
    Local ((H s).step i).joint ((v s).added i) ∧ Local ((H s).step i).prior ((v s).near i)
  test : ∀ k p : ℕ, ∀ᶠ s in l, ∀ i < (H s).length,
    Probe ((H s).step i).joint.data ((v s).added i) k p (√(√(a s)))⁻¹ ∧
    Probe ((H s).step i).prior.data ((v s).near i) k p (√(√(a s)))⁻¹

theorem Neighborhood.normalized (h : Neighborhood l a H v B) :
    ∀ᶠ s in l, ∀ x ∈ (H s).law.atoms, ((v s).rows x).Normalized (H s).length := by
  filter_upwards [h.law] with s hs x hx i hi
  exact ⟨(hs i hi).1.normalized _ (((H s).step i).joint.maps _ hx),
    (hs i hi).2.normalized _ (((H s).step i).prior.maps _ hx)⟩

theorem Barriers.source (h : Barriers l a H v) (ha : Meet.PositiveScale l a)
    (hn : Neighborhood l a H v B) : Fixed.Source l a H v B where
  length := hn.length
  mass := hn.mass
  normalized := hn.normalized
  separation := h.separation ha
  coefficient k p := by
    have he : ∀ᶠ s in l, ∀ i < (H s).length,
        ∑ x ∈ (H s).law.atoms, (H s).law.q x * |coeff k (((v s).rows x).defect i)|^p ≤ 1 := by
      cases p with
      | zero =>
        filter_upwards [hn.mass] with s hm i _
        simpa only [pow_zero, mul_one] using hm.2
      | succ p => simpa only [pow_zero] using h.moment ha k p 0
    filter_upwards [ha.pos, ha.zero.eventually_le_const zero_lt_one, hn.mass, hn.law,
      hn.test k (p-2), he] with s hs hu hm ht hp he
    have hc : 1 ≤ (√(√(a s)))⁻¹ :=
      (one_le_inv₀ (sqrt_pos.mpr (sqrt_pos.mpr hs))).mpr
        (by simpa using sqrt_le_sqrt (sqrt_le_sqrt hu))
    intro i hi j
    cases i with
    | none =>
      refine le_trans ?_ (hm.2.trans hc)
      refine sum_le_sum fun x hx => mul_le_of_le_one_right ((H s).law.right x hx)
        (pow_le_one₀ (abs_nonneg _) ?_)
      fin_cases j <;> simp [Fixed.Axis.slot, Fixed.Axis.rows, (v s).start x hx, coeff_one] <;>
        split <;> simp
    | some i =>
      have hi' := mem_range.mp (some_mem_insertNone.mp hi)
      fin_cases j
      · exact (he i hi').trans hc
      · exact (ht i hi').1.moment hm.2 hc (hp i hi').1
      · exact (ht i hi').2.moment hm.2 hc (hp i hi').2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield
