module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Angle

/-!
# Removing the good-table condition

Compare each endpoint to the same intermediate rotation. The two
analytic functions for each comparison use the order and the time
axis at their respective starting positions. Their values need only
be identified approximately with the lattice moments on real shears.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter Set Metric
open scoped Topology

namespace Shear

open QFTInfra.Foundation
open Grid (turn)

variable {t j : Fin 3} {n : ℕ} {N r γ ε : ℝ} {x : Config 2 n}

open Grid (Law)

/-- Uniform holomorphic control and the rounding error on the real segment. -/
def Curve (N C : ℝ) (F : ℝ → ℝ) : Prop :=
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 4) ∧
    (∀ z ∈ ball (0 : ℂ) 4, ‖f z‖ ≤ Real.exp (C*N^17)) ∧
    ∀ a ∈ Icc (0 : ℝ) 1, ‖f a - (F a : ℂ)‖ ≤ Real.exp (-(3*N^8))

/-- The near-orthogonality exclusions are the only restrictions beyond
a small positive lower bound on projected differences. -/
def GoodBound (ν : Law) (R N : ℝ) (m : ℕ) : Prop :=
  ∀ n < m, ∀ (t j : Fin 3) (h : t ≠ j) (θ : ℝ) (l : Fin n → Fin 2) (x : Config 2 n),
    Gap t j (Real.exp (-(N^6)) / 2) x → Good t j (gamma N) x →
    |pointMoment ν R l (rotate h θ x) - pointMoment ν R l x| ≤ Real.exp (-(2*N^8))

/-- The two real traces are compared using the same tangential displacement.
The relative projection condition is imposed only after rotation. -/
def Curves (ν : Law) (R N : ℝ) (m : ℕ) (C : ℝ) : Prop :=
  ∀ n < m, ∀ (t j : Fin 3) (h : t ≠ j) (θ : ℝ) (l : Fin n → Fin 2) (x : Config 2 n),
    Separated t (Real.exp (-(N^6))) x →
    Regular t j (N^3)⁻¹ (rotate h θ x) →
    ∃ r : ℝ, (N^4)⁻¹ ≤ r ∧ r ≤ 1/4 ∧
      Curve N C (fun a => pointMoment ν R l (slide t j (r*a) ∘ x)) ∧
      Curve N C (fun a => pointMoment ν R l (rotate h θ (slide t j (r*a) ∘ x)))

variable {C R : ℝ} {ν : Law} {m : ℕ}

private theorem transfer_error {u v : ℝ} {a b : ℂ} {δ : ℝ}
    (ha : ‖a - (u : ℂ)‖ ≤ δ) (hb : ‖b - (v : ℂ)‖ ≤ δ) :
    abs (‖a - b‖ - |u - v|) ≤ 2 * δ := by
  rw [← Real.norm_eq_abs (u-v), ← Complex.norm_real (u-v), Complex.ofReal_sub]
  refine (abs_norm_sub_norm_le (a-b) ((u : ℂ) - (v : ℂ))).trans ?_
  rw [sub_sub_sub_comm, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add ha hb)

theorem compare_curves (h : t ≠ j) (hN : 2000 ≤ N) (hn : (n : ℝ) ≤ 2*N)
    (hr : (N^4)⁻¹ ≤ r) (hu : r ≤ 1/4)
    (hrem : 10 * Real.exp (C * N^17) * (1 / 2 : ℝ)^degree N ≤ Real.exp (-(3 * N^8)))
    {F G : ℝ → ℝ} (hf : Curve N C F) (hg : Curve N C G)
    (hb : ∀ y ∈ Icc (0 : ℝ) 1, Good t j (gamma N) (slide t j (r*y) ∘ x) →
      |F y - G y| ≤ Real.exp (-(2*N^8))) :
    |F 0 - G 0| ≤ 16 * Real.exp (-(2*N^8)) := by
  obtain ⟨f, hfd, hfm, hfe⟩ := hf
  obtain ⟨g, hgd, hgm, hge⟩ := hg
  have hm (z) (hz : z ∈ ball (0 : ℂ) 4) : ‖(f-g) z‖ ≤ 2 * Real.exp (C*N^17) := by
    rw [Pi.sub_apply, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hfm _ hz) (hgm _ hz))
  have hc := (good_cover h hN hn hr hu x).disk (by positivity) (hfd.sub hgd) hm
    (B := Real.exp (-(2 * N^8)) + 2 * Real.exp (-(3 * N^8))) (by
      intro y hy he
      have hh := (abs_le.mp (transfer_error (hfe y hy) (hge y hy))).2
      rw [Pi.sub_apply]
      linarith only [hh, hb y hy he])
  rw [Pi.sub_apply] at hc
  have h0 := (abs_le.mp (transfer_error (hfe 0 (left_mem_Icc.mpr zero_le_one))
    (hge 0 (left_mem_Icc.mpr zero_le_one)))).1
  rw [Complex.ofReal_zero] at h0
  have he : Real.exp (-(3*N^8)) ≤ Real.exp (-(2*N^8)) :=
    Real.exp_le_exp.mpr (by linarith only [show 0 ≤ N^8 by positivity])
  linarith only [he, hrem, h0, hc]

private theorem compare_midpoint (hb : GoodBound ν R N m) (hc : Curves ν R N m C)
    (hN : 2000 ≤ N) (hm : (m : ℝ) ≤ 2*N)
    (hrem : 10 * Real.exp (C * N^17) * (1 / 2 : ℝ)^degree N ≤ Real.exp (-(3 * N^8)))
    (hn : n < m) (h : t ≠ j) (θ : ℝ) (l : Fin n → Fin 2)
    (hx : Separated t (Real.exp (-(N^6))) x)
    (ha : Regular t j (N^3)⁻¹ (rotate h θ x)) :
    |pointMoment ν R l (rotate h θ x) - pointMoment ν R l x| ≤
      16 * Real.exp (-(2*N^8)) := by
  obtain ⟨r, hr, hu, hf, hg⟩ := hc n hn t j h θ l x hx ha
  have hl := compare_curves (x := x) h hN ((Nat.cast_le.mpr hn.le).trans hm) hr hu
    hrem hg hf (fun a h' he => hb n hn t j h θ l _
      ((gap_of_separated j hx).slide h (shear_size hN hr hu h')) he)
  have he : slide t j (r*0) ∘ x = x := by ext i; simp
  rwa [he] at hl

/-- Reduction of the pointwise lattice rotation estimate to the
good-table estimate and the two holomorphic curves. -/
theorem planeBound (hb : GoodBound ν R N m) (hc : Curves ν R N m C)
    (hN : 2000 ≤ N) (hm : (m : ℝ) ≤ 2*N)
    (hrem : 10 * Real.exp (C * N^17) * (1 / 2 : ℝ)^degree N ≤ Real.exp (-(3 * N^8))) :
    PlaneBound ν R N m := by
  intro t j h θ n hn l x hx hy
  change Separated t _ (rotate h θ x) at hy
  change |pointMoment ν R l (rotate h θ x) - pointMoment ν R l x| ≤ _
  obtain ⟨β, hβ⟩ := intermediate h hN ((Nat.cast_le.mpr hn.le).trans hm) x
  have he : rotate h (β-θ) (rotate h θ x) = rotate h β x := by
    rw [rotate_add, sub_add_cancel]
  have h₁ := compare_midpoint hb hc hN hm hrem hn h β l hx hβ
  have h₂ := compare_midpoint hb hc hN hm hrem hn h (β-θ) l hy (by rwa [he])
  rw [he, abs_sub_comm] at h₂
  refine (abs_sub_le _ (pointMoment ν R l (rotate h β x)) _).trans
    ((add_le_add h₂ h₁).trans ?_)
  rw [← add_mul, show (16 : ℝ) + 16 = 32 by norm_num]
  have hu : 32 ≤ Real.exp (N^8) := by
    have hv : 1 ≤ N := by linarith only [hN]
    linarith only [Real.add_one_le_exp (N^8), hN, le_self_pow₀ hv (by decide : 8 ≠ 0)]
  exact (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)

theorem eventually_planeBound (C : ℝ) : ∀ᶠ N : ℝ in atTop,
    ∀ (ν : Law) (R : ℝ) (m : ℕ), (m : ℝ) ≤ 2*N →
      GoodBound ν R N m → Curves ν R N m C → PlaneBound ν R N m := by
  filter_upwards [eventually_ge_atTop 2000, remainder C] with N hN he _ _ _ hm hb hc
  exact planeBound hb hc hN hm he

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
