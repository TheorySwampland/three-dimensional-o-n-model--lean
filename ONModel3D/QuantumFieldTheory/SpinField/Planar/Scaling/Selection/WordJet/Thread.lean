module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Terminal

/-! Cross-level changes of base for a sparsely read record. First
compare local rows and control the two paths in their own laws. Then
recover all requested homogeneous terms and forget arbitrary parts of
the record through the same channel on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Reports

open Filter Finset Real
open Meet.Sparse
open scoped Classical

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {H : ι → History}
    {z : ∀ s, Path (H s)} {k B : ℕ}

/-- Total variation in the weighted inner seminorm. -/
theorem terminal (h : Reports l a H z k B) (ha : Meet.PositiveScale l a)
    (hm : ∀ᶠ s in l, ∑ x ∈ (H s).law.atoms, (H s).law.q x ≤ 1)
    (hc : ∀ A : ℕ, ∀ᶠ s in l,
      (H s).Accurate (a s ^ (1-1/4:ℝ)) (a s ^ A) (a s ^ A) (√(a s))) (A : ℕ) :
    ∀ᶠ m in atTop, ∀ᶠ s in l, (z s).terminal k m (a s) ≤ a s^A := by
  have ht := Path.relative_along ha h.length hc (h.estimates ha) (2*(A+2))
  filter_upwards [ht] with m h₀
  filter_upwards [ha.pos, ha.zero.eventually_le_const (by norm_num : (0:ℝ) < 1/4), hm,
    h.source_second ha m, h.target_second ha, h₀] with s hs hu hp h₁ h₂ h₃
  exact Path.terminal_power hs hu h₃ hp h₁ h₂

/-- For fixed k all degrees up to k are controlled at once. The outer
cutoff m is fixed before the limit, and may be increased arbitrarily
with the same precision. -/
theorem transfer (h : Reports l a H z k B) (ha : Meet.PositiveScale l a)
    (hm : ∀ᶠ s in l, ∑ x ∈ (H s).law.atoms, (H s).law.q x ≤ 1)
    (hc : ∀ A : ℕ, ∀ᶠ s in l,
      (H s).Accurate (a s ^ (1-1/4:ℝ)) (a s ^ A) (a s ^ A) (√(a s))) (A : ℕ) :
    ∀ᶠ m in atTop, ∀ᶠ s in l, ∀ j ≤ k,
      Meet.Sparse.variation (H s).law.atoms ((z s).targetRow j) ((z s).sourceRow m j) ≤ a s ^ A := by
  filter_upwards [h.terminal ha hm hc (A+k)] with m h₀
  filter_upwards [ha.pos, ha.zero.eventually_le_const zero_lt_one, h₀] with s hs hu he
  exact fun _ hj => Path.recover hs hu he hj

/-- The comparison is stable under all common postprocessings of a
given terminal list. Only the final two assumptions involve the kernel. -/
theorem postprocess (h : Reports l a H z k B) (ha : Meet.PositiveScale l a)
    (hm : ∀ᶠ s in l, ∑ x ∈ (H s).law.atoms, (H s).law.q x ≤ 1)
    (hs : ∀ A : ℕ, ∀ᶠ s in l, (H s).Screen (a s ^ (1-1/4:ℝ)) (a s^A))
    (hf : ∀ A : ℕ, ∀ᶠ s in l, (H s).Shield (a s ^ A)) (A : ℕ) :
    ∀ᶠ m in atTop, ∀ᶠ s in l, ∀ j ≤ k, ∀ (Y : Type) (T : Finset Y)
      (K : (H s).law.Ω → Y → ℝ),
      (∀ x ∈ (H s).law.atoms, ∀ y ∈ T, 0 ≤ K x y) →
      (∀ x ∈ (H s).law.atoms, ∑ y ∈ T, K x y ≤ 1) →
      Meet.Sparse.variation T
        (fun y => ∑ x ∈ (H s).law.atoms, (z s).targetRow j x * K x y)
        (fun y => ∑ x ∈ (H s).law.atoms, (z s).sourceRow m j x * K x y) ≤ a s ^ A := by
  filter_upwards [h.transfer ha hm (Meet.Sparse.precise ha h.length hs hf) A] with m hv
  filter_upwards [hv] with s ht j hj Y T K hn hk
  exact (Meet.Sparse.postprocess _ _ _ _ _ hn hk).trans (ht j hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Reports
