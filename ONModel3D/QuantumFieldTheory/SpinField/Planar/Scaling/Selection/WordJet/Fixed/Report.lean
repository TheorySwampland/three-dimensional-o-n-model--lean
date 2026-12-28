module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Fixed.Source

/-! One real stationary law and a single graded expansion give the
two report paths. The theorem constructs the constant rows and checks
their separation and moment bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Fixed

open PowerSeries Finset Filter Real
open Meet.Sparse

variable {ι J K : Type*} {l : Filter ι} {a : ι → ℝ} {H : ι → History}
    {v : ∀ s, Axis (H s)} {B : ℕ} {d : ℕ → J → ι → ℝ} {r : ℕ → K → ι → ℝ}

theorem Source.reports (h : Source l a H v B) (ha : Meet.PositiveScale l a)
    (ht : Tests l a H v d r) :
    Thread.Reports l a H (fun s => (v s).path (a s)) 0 B where
  length := h.length
  normalized := h.normalized.mono fun s hs x hx => (v s).normalized (hs x hx)
  source m p := by
    filter_upwards [ha.pos, h.rows ha m p] with s hs hu
    intro i hi
    simp only [Axis.row _ hs]
    exact hu i hi
  target p := by
    have he := ha.zero.sqrt.const_mul ((2:ℝ)^p)
    rw [sqrt_zero, mul_zero] at he
    filter_upwards [ha.pos, he.eventually_le_const zero_lt_one, h.mass] with s hs hu hm
    intro i _
    simp only [Axis.target_row, ← sum_mul]
    refine (mul_le_of_le_one_left (pow_nonneg (by norm_num) _) hm.1).trans ?_
    rwa [← one_div, le_div_iff₀ (sqrt_pos.mpr hs)]
  firstLoss m A := by
    filter_upwards [ha.pos, h.loss ha m A] with s hs hu i hi
    simpa only [Axis.defect, radius_embed hs] using hu i hi
  secondLoss A := by
    filter_upwards [ha.pos] with s hs i _
    simpa [Thread.Chain.defect, Thread.Path.target, Axis.path] using pow_nonneg hs.le A
  variation := ht.bound ha 0

theorem Source.expansion (h : Source l a H v B) (ha : Meet.PositiveScale l a)
    (ht : Tests l a H v d r)
    (hc : ∀ A : ℕ, ∀ᶠ s in l,
      (H s).Accurate (a s ^ (1-1/4:ℝ)) (a s ^ A) (a s ^ A) (√(a s))) :
    Meet.Sparse.Expansion l a H (fun s => (v s).path (a s)) 0 B :=
  (h.reports ha ht).expansion ha (h.mass.mono fun _ hs => hs.2) hc
    (Eventually.of_forall fun _ _ _ => by simp [Axis.path])

/-- This conclusion only involves ordinary masses and the scalar
coefficients of the actual expansion. Positive-degree data at the
stationary point never enter. -/
theorem Source.full (h : Source l a H v B) (ha : Meet.PositiveScale l a)
    (ht : Tests l a H v d r)
    (hs : ∀ A : ℕ, ∀ᶠ s in l, (H s).Screen (a s ^ (1-1/4:ℝ)) (a s^A))
    (hf : ∀ A : ℕ, ∀ᶠ s in l, (H s).Shield (a s^A)) (A : ℕ) :
    ∀ᶠ m in atTop, ∀ᶠ s in l, Meet.Sparse.variation (H s).law.atoms (H s).law.p
      (fun x => (H s).law.q x * evaluate (a s) m ((v s).full x (H s).length)) ≤ a s ^ A := by
  simpa only [Axis.evaluation_eq] using
    (h.expansion ha ht (Meet.Sparse.precise ha h.length hs hf)).full ha A

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Fixed
