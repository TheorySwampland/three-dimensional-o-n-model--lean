module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel.Average

/-! Pass from k pairs to k+1 pairs. On dipoles with a small response
the determinant controls the inserted reading. The remaining dipoles
are paid for by their mean response and the second moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel

open Critical Finset StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Bridge.Arm (readCharge)
open scoped BigOperators

variable {β N g a t D : ℝ} {r R k : ℕ} {ν : Collision.State} {p q : Charge Site}

def Lower (ν : Collision.State) (r : ℕ) (g a : ℝ) : Prop :=
  ∀ i : Ends r, a ≤ normalized (readCharge ν) g 1 (atom Subtype.val i)

def balance (a D : ℝ) (k : ℕ) : ℝ :=
  2 * (price D 2 + price D (k+2)) + (1 + (1+a) * price D (k+1))

private theorem scalar {u v b c s : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hu : a ≤ u) (hb : 0 ≤ b) (hc : 0 ≤ c) (hv : v^2 ≤ s) (hs : c^2 ≤ s) :
    a*c ≤ |u*c - v*b| + t * (1 + (1+a) * s) + a/t^2*b := by
  have hs' := (sq_nonneg _).trans hs
  have h₁ : 0 ≤ a/t^2*b := by positivity
  by_cases h : b ≤ t
  · have h₂ : v ≤ 1 + (1+a)*s := by
      nlinarith only [sq_nonneg (v-1),hv,hs',mul_nonneg ha.le hs']
    have h₃ := mul_le_mul h₂ h hb (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hu hc,le_abs_self (u*c-v*b),h₁,h₃]
  have h₂ : 1 ≤ t⁻¹*b := (le_inv_mul_iff₀ ht).mpr (by simpa using (not_le.mp h).le)
  have h₃ : c ≤ t*s + b/t^2 := by
    apply le_of_mul_le_mul_left _ ht
    rw [mul_add,← mul_assoc,← sq,show t*(b/t^2) = t⁻¹*b by field_simp]
    nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg t),sq_nonneg (t*c-1),h₂,
      sq_nonneg (t*c)]
  have h₄ := mul_le_mul_of_nonneg_left h₃ ha.le
  rw [mul_add,mul_div_assoc',mul_comm a b] at h₄
  nlinarith only [h₄,abs_nonneg (u*c-v*b),ht,mul_nonneg ht.le hs',
    show b*a/t^2 = a/t^2*b by ring]

private theorem both_square {w z : Charge Site → ℝ} (i : Ends r)
    (hq : Rep r k q) (hs : ∀ y, Rep r (k+1) y → |w y| ≤ z y) :
    both w (atom Subtype.val i) q ^ 2 ≤ both (fun y => z y ^ 2) (atom Subtype.val i) q := by
  have hl (y) (hy : Rep r (k+1) y) : w y ^ 2 ≤ z y ^ 2 :=
    (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (hs y hy) 2)
  have h₁ := hl _ (hq.push i)
  have h₂ := hl _ (hq.inv.push i)
  unfold both
  rw [div_eq_mul_inv (atom _ _) q]
  nlinarith only [h₁,h₂,sq_nonneg (w (atom Subtype.val i * q) - w (atom Subtype.val i * q⁻¹))]

theorem Control.step (h : Control β ν p r R N g) (ha : 0 < a) (hl : Lower ν r g a)
    (ht : 0 < t) (hq : Rep r k q) (i : Ends r) :
    let x := atom Subtype.val i
    let w := value ν p N
    a * both (normalized w g (k+1)) x q ≤
      |discrepancy (readCharge ν) w g k q x| +
      t * (1 + (1+a) * both (fun y => normalized (cap β R) g (k+1) y ^ 2) x q) +
      a/t^2 * normalized w g 1 x := by
  intro x w
  have hg := pow_pos h.unit (k+1)
  refine scalar ha ht (hl i) (h.nonneg _ _) (div_nonneg (add_nonneg (h.nonneg _ _)
    (h.nonneg _ _)) zero_le_two) (both_square i hq ?_) (both_square i hq ?_)
  · intro y hy
    have hb := hy.row h.row h.fits
    rw [one_mul] at hb
    rw [normalized,abs_div,abs_of_pos hg]
    exact div_le_div_of_nonneg_right hb hg.le
  intro y hy
  have hb := hy.outer h.row h.fits h.norm.le h.bound
  unfold w
  rw [normalized,abs_div,abs_of_pos hg,value,abs_div,abs_of_pos h.norm]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ h.norm).mpr (by rwa [mul_comm])) hg.le

theorem Control.transfer (h : Control β ν p r R N g) (ha : 0 < a) (hl : Lower ν r g a)
    (he : Envelope (cap β R) r g D) (ht : 0 < t) (k : ℕ) :
    let A (n : ℕ) := mean r n (normalized (value ν p N) g n)
    a * A (k+1) ≤ A k/t + t * balance a D k + a/t^2 * A 1 := by
  intro A
  let _ : Nonempty (Point r) := ⟨⟨0,mem_box_norm.mpr (by simp)⟩⟩
  have hs := expect_le_expect (s := univ) fun i _ => expect_le_expect (s := univ)
    fun b _ => h.step ha hl ht (q := word Subtype.val (b : Labels r k)) ⟨b,rfl⟩ i
  simp only [← mul_expect,expect_add_distrib,Fintype.expect_const] at hs
  rw [mean_both,mean_both,mean_atom] at hs
  have hh := h.mean_discrepancy he ht k
  rw [expect_comm] at hh
  refine hs.trans ((add_le_add (add_le_add hh (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (he (k+1)) (by positivity))) ht.le))
    le_rfl).trans_eq ?_)
  unfold A balance
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel
end
