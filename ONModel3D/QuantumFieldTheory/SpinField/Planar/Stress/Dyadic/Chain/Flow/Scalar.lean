module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Report.Difference

/-! # Scalar estimates for differentiating products of expectations -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain


open MeasureTheory Filter
open scoped Topology
namespace Flow

/-- Only the estimates are local to the parameter value. -/
structure First (f : ℝ → ℝ) (K t : ℝ) : Prop where
  diff : Differentiable ℝ f
  value : |f t| ≤ K
  rate : |deriv f t| ≤ K

structure Second (f : ℝ → ℝ) (K t : ℝ) : Prop where
  first : First f K t
  next : First (deriv f) K t

variable {f g : ℝ → ℝ} {K L t d : ℝ}

namespace First

theorem nonneg (h : First f K t) : 0 ≤ K := (abs_nonneg _).trans h.value

theorem mono (h : First f K t) (he : K ≤ L) : First f L t :=
  ⟨h.diff, h.value.trans he, h.rate.trans he⟩

theorem add (h : First f K t) (j : First g L t) : First (f + g) (K + L) t := by
  refine ⟨h.diff.add j.diff, (abs_add_le _ _).trans (add_le_add h.value j.value), ?_⟩
  rw [deriv_add (h.diff t) (j.diff t)]
  exact (abs_add_le _ _).trans (add_le_add h.rate j.rate)

theorem sub (h : First f K t) (j : First g L t) : First (f - g) (K + L) t := by
  refine ⟨h.diff.sub j.diff, (abs_sub _ _).trans (add_le_add h.value j.value), ?_⟩
  rw [deriv_sub (h.diff t) (j.diff t)]
  exact (abs_sub _ _).trans (add_le_add h.rate j.rate)

theorem mul (h : First f K t) (j : First g L t) : First (f * g) (2 * (K * L)) t := by
  refine ⟨h.diff.mul j.diff, ?_, ?_⟩
  · rw [Pi.mul_apply, abs_mul]
    exact (mul_le_mul h.value j.value (abs_nonneg _) h.nonneg).trans
      (le_mul_of_one_le_left (mul_nonneg h.nonneg j.nonneg) one_le_two)
  rw [deriv_mul (h.diff t) (j.diff t), two_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul h.rate j.value (abs_nonneg _) h.nonneg)
    (mul_le_mul h.value j.rate (abs_nonneg _) h.nonneg)

end First

namespace Second

theorem mono (h : Second f K t) (he : K ≤ L) : Second f L t :=
  ⟨h.first.mono he, h.next.mono he⟩

theorem add (h : Second f K t) (j : Second g L t) : Second (f + g) (K + L) t := by
  refine ⟨h.first.add j.first, ?_⟩
  have e : deriv (f + g) = deriv f + deriv g :=
    funext fun u => deriv_add (h.first.diff u) (j.first.diff u)
  rw [e]
  exact h.next.add j.next

theorem sub (h : Second f K t) (j : Second g L t) : Second (f - g) (K + L) t := by
  refine ⟨h.first.sub j.first, ?_⟩
  have e : deriv (f - g) = deriv f - deriv g :=
    funext fun u => deriv_sub (h.first.diff u) (j.first.diff u)
  rw [e]
  exact h.next.sub j.next

theorem mul (h : Second f K t) (j : Second g L t) : Second (f * g) (4 * (K * L)) t := by
  refine ⟨(h.first.mul j.first).mono (mul_le_mul_of_nonneg_right (by norm_num)
    (mul_nonneg h.first.nonneg j.first.nonneg)), ?_⟩
  have e : deriv (f * g) = deriv f * g + f * deriv g :=
    funext fun u => deriv_mul (h.first.diff u) (j.first.diff u)
  rw [e]
  exact ((h.next.mul j.first).add (h.first.mul j.next)).mono (by linarith)

theorem step (h : ∀ u ∈ Set.Icc (0 : ℝ) 1, Second f K u)
    (hd : HasDerivAt f d 0) : Report.Step f d K where
  diff u hu := (h u hu).first.diff u
  value := hd.deriv
  next u hu := (h u hu).next.diff u
  bound u hu := (h u hu).next.rate

end Second

end Flow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
