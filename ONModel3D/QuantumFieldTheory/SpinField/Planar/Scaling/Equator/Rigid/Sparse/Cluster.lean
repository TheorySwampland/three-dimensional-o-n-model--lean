module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Shift.Support
import Mathlib.Tactic.Linarith

/-! Separate two compact real words in one spatial direction. The
OS cluster clause applies even when no pointwise cluster property
is known for the separated kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse

open Critical Critical.Interaction Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open Rotation (productTest productTest_apply moment_product)
open FirstZero.Ball (RealWord Separate)
open FirstZero.Local (shift_support)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe shiftProbe_apply)
open scoped Topology

variable {n m : ℕ} {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {f : Fin n → RealTest} {g : Fin m → RealTest}

def offset (t : ℝ) : Point 2 := ![0, t, 0]

def join (f : Fin n → RealTest) (g : Fin m → RealTest) (t : ℝ) : Fin (n+m) → RealTest :=
  Fin.append f (fun i => shiftProbe (offset t) (g i))

theorem compact (hf : ∀ i, HasCompactSupport ⇑(f i)) (hg : ∀ i, HasCompactSupport ⇑(g i))
    (t : ℝ) : ∀ i, HasCompactSupport ⇑(join f g t i) := by
  intro i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [join, Fin.append_left]
    exact hf i
  rw [join, Fin.append_right]
  exact (hg j).comp_homeomorph (Homeomorph.subRight (offset t))

private theorem apart (hf : ∀ i, HasCompactSupport ⇑(f i)) (hg : ∀ i, HasCompactSupport ⇑(g i)) :
    ∀ᶠ t in atTop, ∀ i j, Disjoint (tsupport ⇑(f i))
      (tsupport ⇑(shiftProbe (offset t) (g j))) := by
  have hc : IsCompact ((⋃ i, tsupport ⇑(f i)) ∪ ⋃ j, tsupport ⇑(g j)) :=
    (isCompact_iUnion hf).union (isCompact_iUnion hg)
  obtain ⟨L, _, hb⟩ := hc.isBounded.exists_pos_norm_le
  filter_upwards [eventually_gt_atTop (L + L)] with t ht i j
  apply Set.disjoint_left.mpr
  intro x hx hy
  have h₁ := hb x (.inl (Set.mem_iUnion.mpr ⟨i, hx⟩))
  have h₂ := hb (x - offset t) (.inr (Set.mem_iUnion.mpr ⟨j, shift_support _ _ hy⟩))
  have he : t ≤ ‖offset t‖ := by
    have h := norm_le_pi_norm (offset t) (1 : Fin 3)
    exact (le_abs_self t).trans
      (show |t| ≤ ‖offset t‖ by simpa [offset, Real.norm_eq_abs] using h)
  have hs := (norm_sub_le x (x - offset t)).trans (add_le_add h₁ h₂)
  rw [sub_sub_cancel] at hs
  exact ht.not_ge (he.trans hs)

theorem separate (hf : ∀ i, HasCompactSupport ⇑(f i)) (hg : ∀ i, HasCompactSupport ⇑(g i))
    (hd : Separate f) (he : Separate g) :
    ∀ᶠ t in atTop, Separate (join f g t) := by
  filter_upwards [apart hf hg] with t ht
  intro i j hij
  cases i using Fin.addCases <;> cases j using Fin.addCases
  · rw [join, Fin.append_left, Fin.append_left]
    exact hd (fun h => hij (congrArg _ h))
  · rw [join, Fin.append_left, Fin.append_right]
    exact ht _ _
  · rw [join, Fin.append_right, Fin.append_left]
    exact (ht _ _).symm
  rw [join, Fin.append_right, Fin.append_right]
  exact (Disjoint.preimage (fun x => x - offset t) (he (fun h => hij (congrArg _ h)))).mono
    (shift_support _ _) (shift_support _ _)

theorem cluster (hr : Reconstructs μ M W) (l : Fin n → Fin 2) (b : Fin m → Fin 2)
    (f : Fin n → RealTest) (g : Fin m → RealTest) :
    Tendsto (fun t => RealWord μ (Fin.append l b) (join f g t)) atTop
      (𝓝 (RealWord μ l f * RealWord μ b g)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R, hR, hc⟩ := hr.2.1.cluster n m l b (productTest f) (productTest g) ε hε
  filter_upwards [eventually_gt_atTop R] with t ht
  have hu : R ^ 2 < ∑ i : Fin 2, (offset t i.succ)^2 := by
    simpa [Fin.sum_univ_two, offset] using pow_lt_pow_left₀ ht hR.le two_ne_zero
  have hx := hc (offset t) rfl hu (productTest (join f g t)) (by
    intro x
    simp only [join, productTest_apply, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
      shiftProbe_apply, Complex.ofReal_mul])
  erw [moment_product hr.1 l f, moment_product hr.1 b g,
    moment_product hr.1 (Fin.append l b) (join f g t)] at hx
  simpa only [ ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, RealWord, Real.dist_eq] using! hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse
end
