module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Form
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Degree

/-! # Good tables along a fixed short tangential shear -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter Set Metric
open scoped Topology

namespace Shear

open QFTInfra.Foundation
open Grid (turn)

variable {t j : Fin 3} {n : ℕ} {N r γ ε : ℝ} {x : Config 2 n}

def gamma (N : ℝ) : ℝ := (N^120)⁻¹

private def safe (t j : Fin 3) (γ r : ℝ) (u v : Point 2) (a : ℝ) : Prop :=
  40 * γ * (projection t j u * projection t j v) ≤
    |dot t j (slide t j (r*a) u) (slide t j (r*a) v)|

private theorem safe_sparse (h : t ≠ j) (hN : 2000 ≤ N)
    (hr : (N^4)⁻¹ ≤ r) (hu : r ≤ 1/4) (u v : Point 2) :
    Sparse (N^46)⁻¹ (safe t j (gamma N) r u v) := by
  have hn : 1 ≤ N := by linarith only [hN]
  have hr' : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hu' : r ≤ 1 := by linarith only [hu]
  have hd : r * (N^46)⁻¹ ≤ 1 :=
    (mul_le_of_le_one_right hr'.le (inv_le_one_of_one_le₀ (one_le_pow₀ hn))).trans hu'
  unfold safe
  simpa only [gamma, dot, slide_first h, slide_second, projection] using
    sparse_dot hr' hu' (by positivity) hd (numerical_gap hN hr) (u t) (u j) (v t) (v j)

theorem shear_size (hN : 2000 ≤ N) (hr : (N^4)⁻¹ ≤ r) (hu : r ≤ 1/4)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : |r*a| ≤ 1/4 := by
  have hr' : 0 < r := lt_of_lt_of_le (by positivity) hr
  rw [abs_of_nonneg (mul_nonneg hr'.le ha.1)]
  exact (mul_le_of_le_one_right hr'.le ha.2).trans hu

private theorem safe_good (h : t ≠ j) (hs : |r * ε| ≤ 1/4) (hg : 0 ≤ γ)
    (u v : Point 2) (he : safe t j γ r u v ε) :
    20 * γ * (projection t j (slide t j (r*ε) u) * projection t j (slide t j (r*ε) v)) ≤
      |dot t j (slide t j (r*ε) u) (slide t j (r*ε) v)| := by
  have hm := mul_le_mul (projection_slide h hs u) (projection_slide h hs v)
    (projection_nonneg ..) (mul_nonneg (by norm_num) (projection_nonneg ..))
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 20 * γ)).trans (le_trans ?_ he)
  have hp := mul_nonneg hg (mul_nonneg (projection_nonneg t j u) (projection_nonneg t j v))
  linarith only [hp]

/-- Every grid point has a neighbor where all pairs of differences
avoid near orthogonality. The number of positions may grow with N. -/
theorem good_cover (h : t ≠ j) (hN : 2000 ≤ N) (hn : (n : ℝ) ≤ 2*N)
    (hr : (N^4)⁻¹ ≤ r) (hu : r ≤ 1/4) (x : Config 2 n) :
    Cover (fun a => Good t j (gamma N) (slide t j (r*a) ∘ x)) (degree N) := by
  let I := Fin n × Fin n × Fin n × Fin n
  let E (i : I) := safe t j (gamma N) r (x i.1 - x i.2.1) (x i.2.2.1 - x i.2.2.2)
  have hc : (Fintype.card I : ℝ) ≤ (2*N)^4 := by
    simp only [I, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact le_trans (le_of_eq (show (n : ℝ) * (n * (n * n)) = (n : ℝ)^4 by ring))
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hn _)
  have hcov := numerical_cover hN hc E (fun _ => safe_sparse h hN hr hu _ _)
  intro a ha
  obtain ⟨b, hb, he, hd⟩ := hcov a ha
  refine ⟨b, hb, ?_, hd⟩
  intro i k a c
  simp only [Function.comp_apply, ← slide_sub]
  exact safe_good h (shear_size hN hr hu hb) (by unfold gamma; positivity) _ _ (he (i,k,a,c))

theorem good_disk {C B : ℝ} {f : ℂ → ℂ} (h : t ≠ j) (hN : 2000 ≤ N)
    (hn : (n : ℝ) ≤ 2 * N) (hr : (N^4)⁻¹ ≤ r) (hu : r ≤ 1/4)
    (hrem : 10 * Real.exp (C * N^17) * (1 / 2 : ℝ)^degree N ≤ Real.exp (-(3 * N^8)))
    (hd : DifferentiableOn ℂ f (ball 0 4))
    (hm : ∀ z ∈ ball (0 : ℂ) 4, ‖f z‖ ≤ Real.exp (C*N^17))
    (hb : ∀ y ∈ Icc (0 : ℝ) 1, Good t j (gamma N) (slide t j (r*y) ∘ x) → ‖f y‖ ≤ B) :
    ‖f 0‖ ≤ 4 * B + Real.exp (-(3 * N^8)) :=
  disk_bound hrem (good_cover h hN hn hr hu x) hd hm hb

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
