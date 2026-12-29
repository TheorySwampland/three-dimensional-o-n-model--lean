module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Square
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Abel

/-! # First and second variations of spectral squared norms -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Variation

open MeasureTheory Set

variable {q r : ℝ}

open Poisson Filter
open scoped Topology InnerProductSpace

variable {σ : Measure ℝ} {C u : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[expose] noncomputable def field (q : ℝ) (h : σ ≤ ENNReal.ofReal C • weight q)
    (g : ℝ → ℝ) (a s : ℝ) (i j : ℕ) :=
  transfer q h (profile q (jet q g i j) a s)

@[expose] noncomputable def first (q : ℝ) (X : ℕ → ℕ → E) (v w : ℝ) :=
  (q*w/2) • X 0 0 + (v • X 1 0 + w • X 0 1)

@[expose] noncomputable def second (q : ℝ) (X : ℕ → ℕ → E) (v w V W : ℝ) :=
  first q X V W + first q
    (fun i j => first q (fun m n => X (i+m) (j+n)) v w) v w

@[expose] noncomputable def low (q : ℝ) (X : ℕ → ℕ → E) (v w : ℝ) :=
  2*⟪X 0 0,first q X v w⟫_ℝ

@[expose] noncomputable def high (q : ℝ) (X : ℕ → ℕ → E) (v w V W : ℝ) :=
  2*‖first q X v w‖^2 + 2*⟪X 0 0,second q X v w V W⟫_ℝ

variable {X : ℝ → ℕ → ℕ → E} {v w : ℝ → ℝ} {V W : ℝ}

private theorem first_deriv
    (h : ∀ i j : ℕ, i+j ≤ 1 →
      HasDerivAt (fun t => X t i j) (first q (fun m n => X u (i+m) (j+n)) (v u) (w u)) u)
    (hv : HasDerivAt v V u) (hw : HasDerivAt w W u) :
    HasDerivAt (fun t => first q (X t) (v t) (w t)) (second q (X u) (v u) (w u) V W) u := by
  have hh := (((hw.const_mul q).div_const 2).smul (h 0 0 (by simp))).add
    ((hv.smul (h 1 0 (by simp))).add (hw.smul (h 0 1 (by simp))))
  refine hh.congr_deriv ?_
  unfold second first
  simp only [Nat.zero_add,Nat.add_zero]
  abel

theorem square_deriv
    (h : ∀ᶠ t in 𝓝 u, ∀ i j : ℕ, i+j ≤ 1 →
      HasDerivAt (fun z => X z i j) (first q (fun m n => X t (i+m) (j+n)) (v t) (w t)) t)
    (hv : HasDerivAt v V u) (hw : HasDerivAt w W u) :
    HasDerivAt (fun t => ‖X t 0 0‖^2) (low q (X u) (v u) (w u)) u ∧
    HasDerivAt (deriv (fun t => ‖X t 0 0‖^2)) (high q (X u) (v u) (w u) V W) u := by
  have ht := h.self_of_nhds
  have hx := ht 0 0 (by simp)
  simp only [Nat.zero_add] at hx
  have he : deriv (fun t => ‖X t 0 0‖^2) =ᶠ[𝓝 u] fun t => low q (X t) (v t) (w t) := by
    filter_upwards [h] with t hh
    exact (hh 0 0 (by simp)).norm_sq.deriv.trans (by simp only [Nat.zero_add,low])
  refine ⟨hx.norm_sq,HasDerivAt.congr_of_eventuallyEq ?_ he⟩
  refine ((hx.inner ℝ (first_deriv ht hv hw)).const_mul 2).congr_deriv ?_
  rw [real_inner_self_eq_norm_sq,mul_add,add_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Variation
