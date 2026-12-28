module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Rank

/-! The two equations may also be solved before extracting subsequences.
Only the determinant of the limiting readings has to be nonzero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response

open Filter
open scoped Topology

variable {ι : Type*} {A : ι → Part → ℝ} {B : ℕ → ι → Part → ℝ}
    {b : Part → ℕ → ℝ}

/-- Evaluation of a row of the Ward system on the two unknown multipliers. -/
def combine (B : ℕ → ι → Part → ℝ) (b : Part → ℕ → ℝ) (n : ℕ) (u : ι) : ℝ :=
  b .diagonal n * B n u .diagonal + b .shear n * B n u .shear

def determinant (A : ι → Part → ℝ) (u v : ι) : ℝ :=
  A u .diagonal * A v .shear - A v .diagonal * A u .shear

theorem Detects.exists_det (h : Detects A) : ∃ u v, determinant A u v ≠ 0 := by
  obtain ⟨u, hu, hu'⟩ := h.curl
  obtain ⟨v, hv⟩ := h.translation
  refine ⟨u, v, ?_⟩
  rw [determinant, show A u .shear = -A u .diagonal by linarith only [hu']]
  convert mul_ne_zero hu hv using 1
  ring

private theorem tendsto_of_mul {x y : ℕ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hy : Tendsto y atTop (𝓝 r)) (h : Tendsto (fun n => x n * y n) atTop (𝓝 r)) :
    Tendsto x atTop (𝓝 1) := by
  have ht := h.div hy hr
  rw [div_self hr] at ht
  apply ht.congr'
  filter_upwards [hy.eventually_ne hr] with n hn using mul_div_cancel_right₀ (x n) hn

theorem solve_pair {u v : ι} (hne : determinant A u v ≠ 0)
    (h₁ : ∀ p, Tendsto (fun n => B n u p) atTop (𝓝 (A u p)))
    (h₂ : ∀ p, Tendsto (fun n => B n v p) atTop (𝓝 (A v p)))
    (hu : Tendsto (fun n => combine B b n u) atTop (𝓝 (A u .diagonal + A u .shear)))
    (hv : Tendsto (fun n => combine B b n v) atTop (𝓝 (A v .diagonal + A v .shear)))
    (p : Part) : Tendsto (b p) atTop (𝓝 1) := by
  have hd : Tendsto (fun n => determinant (B n) u v) atTop (𝓝 (determinant A u v)) :=
    ((h₁ .diagonal).mul (h₂ .shear)).sub ((h₂ .diagonal).mul (h₁ .shear))
  apply tendsto_of_mul hne hd
  cases p with
  | diagonal =>
    have h := (hu.mul (h₂ .shear)).sub (hv.mul (h₁ .shear))
    rw [show (A u .diagonal + A u .shear) * A v .shear -
      (A v .diagonal + A v .shear) * A u .shear = determinant A u v by
        unfold determinant; ring] at h
    refine h.congr fun n => ?_
    dsimp [combine, determinant]
    ring
  | shear =>
    have h := ((h₁ .diagonal).mul hv).sub ((h₂ .diagonal).mul hu)
    rw [show A u .diagonal * (A v .diagonal + A v .shear) -
      A v .diagonal * (A u .diagonal + A u .shear) = determinant A u v by
        unfold determinant; ring] at h
    refine h.congr fun n => ?_
    dsimp [combine, determinant]
    ring

/-- Exact finite-mesh inversion needs no separate bound on the products. -/
theorem Detects.solve (h : Detects A)
    (href : ∀ u p, Tendsto (fun n => B n u p) atTop (𝓝 (A u p)))
    (hL : ∀ u, Tendsto (fun n => combine B b n u) atTop
      (𝓝 (A u .diagonal + A u .shear)))
    (p : Part) : Tendsto (b p) atTop (𝓝 1) := by
  obtain ⟨u, v, he⟩ := h.exists_det
  exact solve_pair he (href u) (href v) (hL u) (hL v) p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response
end
