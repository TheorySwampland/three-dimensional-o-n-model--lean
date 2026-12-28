module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Bound

/-! # Simultaneous Taylor expansion on the two legs

The sum over the second direction is evaluated inside the original
ball. Re-expanding at this translated centre then sums the first
direction. Both steps use the same ball for every derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

open scoped ENNReal NNReal

namespace Jet

variable {u v z : Space} {r : ℝ≥0∞} {f : Entries}

theorem System.sum (h : System f u v) (hz : z ≠ 0)
    (hs : ∀ i, Series (f i 0) z r)
    (he : ∀ y ∈ Metric.eball z r, y ≠ 0)
    {D : ℝ≥0} (hu : ‖u‖ ≤ D) (hv : ‖v‖ ≤ D) (hr : (↑(2*D) : ℝ≥0∞) < r) :
    HasSum (fun ij : ℕ × ℕ => (ij.1.factorial : ℝ)⁻¹ *
      ((ij.2.factorial : ℝ)⁻¹ * f ij.1 ij.2 z)) (f 0 0 (z+u+v)) := by
  have hvu : (‖u‖₊:ℝ≥0∞) + ‖v‖₊ < r := by
    apply lt_of_le_of_lt _ hr
    rw [two_mul, ENNReal.coe_add]
    exact add_le_add (ENNReal.coe_le_coe.mpr hu) (ENNReal.coe_le_coe.mpr hv)
  have hv' : (‖v‖₊:ℝ≥0∞) < r := lt_of_le_of_lt (le_add_left le_rfl) hvu
  have hu' : (‖u‖₊:ℝ≥0∞) < r - ‖v‖₊ := lt_tsub_iff_right.mpr hvu
  have hvz : z+v ≠ 0 := he _ (by simpa [Metric.mem_eball, eDist_eq_eNorm_sub, eNorm_eq_nnNorm] using hv')
  obtain ⟨p,hp⟩ := hs 0
  have ht := (h.summable hz (hs 0) hu hv hr).hasSum
  have hs' := ht.prod_fiberwise (g := fun n : ℕ => (n.factorial:ℝ)⁻¹ * f n 0 (z+v))
    (fun n => (h.transpose.left_sum n hz (hs n) hv').mul_left _)
  have hv'' := h.left_sum 0 hvz ⟨_,hp.changeOrigin hv'⟩ hu'
  rw [add_right_comm z u v, ← hs'.unique hv'']
  exact ht

def scale (t : ℝ) (f : Entries) : Entries :=
  fun i j => (t^(i+j)) • f i j

theorem System.scale (h : System f u v) (t : ℝ) :
    System (Jet.scale t f) (t • u) (t • v) := by
  constructor
  · intro i j y hy
    exact (h.analytic i j y hy).const_smul (c := t^(i+j))
  · intro i j y hy
    unfold Jet.scale
    rw [fderiv_const_smul_field, Pi.smul_apply, Pi.smul_apply, smul_apply,
      map_smul,h.first i j y hy, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    rw [Nat.add_right_comm i 1 j, pow_succ, mul_assoc]
  · intro i j y hy
    unfold Jet.scale
    rw [fderiv_const_smul_field, Pi.smul_apply, Pi.smul_apply, smul_apply,
      map_smul,h.second i j y hy, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    rw [← Nat.add_assoc, pow_succ, mul_assoc]

theorem System.local_sum (h : System f u v) (hz : z ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ i j : ℕ, HasSum (fun nm : ℕ × ℕ =>
      (nm.1.factorial:ℝ)⁻¹ * ((nm.2.factorial:ℝ)⁻¹ *
        (t^(nm.1+nm.2) * f (i+nm.1) (j+nm.2) z))) (f i j (z+t • u+t • v)) := by
  obtain ⟨r,hr,he,hs⟩ := h.common_radius hz
  let D (t : ℝ) := ‖t • u‖₊ + ‖t • v‖₊
  have hc : Continuous (fun t : ℝ => (↑(2 * D t) : ℝ≥0∞)) := by
    unfold D
    fun_prop
  have h₀ : (↑(2 * D 0) : ℝ≥0∞) < r := by simpa [D] using hr
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h₀)] with t ht
  intro i j
  let g := fun n m => f (i+n) (j+m)
  have hv (n : ℕ) : Series (Jet.scale t g n 0) z r := by
    obtain ⟨p,hp⟩ := hs (i+n) (j+0)
    exact ⟨_, hp.const_smul (c := t^(n+0))⟩
  have h₁ : ‖t • u‖ ≤ (D t : ℝ) := by simp [D]
  have h₂ : ‖t • v‖ ≤ (D t : ℝ) := by simp [D]
  simpa only [Jet.scale, g, Pi.smul_apply, smul_eq_mul, add_zero, pow_zero, one_mul]
    using ((h.shift i j).scale t).sum hz hv he h₁ h₂ ht

end Jet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
