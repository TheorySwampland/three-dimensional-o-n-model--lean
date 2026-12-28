module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Integer

/-! One lattice unit for a convergent pair of corners and a fixed
physical gap. Eroding each face by any number of steps up to this
unit preserves the size assumptions of the increment estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block

open Critical Filter QFTInfra.Foundation
open scoped Topology

variable {a : ℕ → Spacing} {e : ℕ → Site × Site} {u v : Point 2} {δ : ℝ}

private theorem room {t : Spacing} {q : ℕ} {D : Site × Site}
    (ht : t.val ≤ 1) (hq : 1 ≤ q) (hn : 1 ≤ Layer.radius t / q)
    (h : ∀ j, |t.val * D.1 j| ≤ q ∧ |t.val * D.2 j| ≤ q ∧
      204 ≤ (t.val * D.2 j - t.val * D.1 j)*q)
    (k : ℕ) (hk : k ≤ Layer.radius t / q) :
    Size (erode D k) (Layer.radius t / q) (Unit.factor q) := by
  have hp := hn.trans (Nat.div_le_self (Layer.radius t) q)
  have hw : 2*(q*Layer.radius t)+1 ≤ Unit.factor q * (Layer.radius t/q) := by
    rw [Unit.factor,mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_left (2*q+1) (Unit.cover hq hn))
    rw [add_mul (2*q),one_mul,mul_assoc 2 q]
    omega
  intro i
  have h₁ := Unit.point ht (h i).1
  have h₂ := Unit.point ht (h i).2.1
  have h₃ := Unit.length ht hq (h i).2.2
  simp only [erode,← Nat.cast_mul]
  omega

theorem scale (ha : Vanishing a) (hw : ∀ j, u j < v j)
    (hu : Tendsto (fun i => location (a i) (e i).1) atTop (𝓝 u))
    (hv : Tendsto (fun i => location (a i) (e i).2) atTop (𝓝 v))
    (hδ : 0 < δ) :
    ∃ M : ℕ, ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧ ∀ᶠ i in atTop,
      1 ≤ n i ∧ Layer.radius (a i) ≤ M*n i ∧ n i ≤ M*Layer.radius (a i) ∧
      Size (e i) (n i) M ∧ (∀ k ≤ n i, Size (erode (e i) k) (n i) M) ∧
      (e i).1 ∈ box (M*n i) ∧ (e i).2 ∈ box (M*n i) ∧
      16*(a i).val*n i ≤ δ := by
  obtain ⟨q,hq,hq',hz⟩ := Unit.divisor hw hδ
  have h := Unit.diverges ha hq
  have hM : 2*q ≤ Unit.factor q := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  refine ⟨Unit.factor q,_,h,?_⟩
  filter_upwards [Unit.coordinates hu hv hz,h.eventually_ge_atTop 1,
    (show Tendsto (fun i => (a i).val) atTop (𝓝 0) from ha).eventually_le_const zero_lt_one]
    with i he hn hi
  have hx := room hi hq hn he
  refine ⟨hn,(Unit.cover hq hn).trans (Nat.mul_le_mul_right _ hM),
    (Nat.div_le_self _ _).trans (Nat.le_mul_of_pos_left _ (by omega)),?_,hx,
    Unit.corner hi hq hn (fun j => (he j).1),
    Unit.corner hi hq hn (fun j => (he j).2.1),Unit.clearance hi hq hq'⟩
  simpa [erode] using hx 0 (Nat.zero_le _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block
