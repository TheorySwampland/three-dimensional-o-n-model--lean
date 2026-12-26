module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Film.Definition

/-! Completing the central Gaussian square absorbs the original
angular spin interaction into the two families of endpoint factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Film

open Finset MeasureTheory PhaseDiagram Four.Stream
open LayerBridge.Capacity (exchange)
open Leaf (Side corner)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ : ℝ}

variable (G : Graph N V E)

theorem A_film (r : History N V E m) (θ : Frame V E m → Circle) (j : V) (p : Bool) :
    G.A (G.film r θ).1.1 j p =
      (‖G.A r.1.1 j p‖ : ℂ) * θ (p,.inl (.inl j)) :=
  A_pose G r.1.1 (fun q i => θ (q,.inl (.inl i))) j p

theorem norm_A_film (r : History N V E m) (θ : Frame V E m → Circle) (j : V) (p : Bool) :
    ‖G.A (G.film r θ).1.1 j p‖ = ‖G.A r.1.1 j p‖ := by
  rw [A_film, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]

theorem norm_center_film (r : History N V E m) (θ : Frame V E m → Circle) (l : Center E) :
    ‖(G.film r θ).1.2 l‖ = |r.1.2 l| := by
  simp [Graph.film]

variable [Fintype V] [Fintype E]

omit [Fintype V] in
theorem exterior_sum (σ : V → Spin N) :
    (∑ e, G.exterior σ e) =
      G.H σ + ∑ l : Center E, -(G.β * ‖G.A σ (G.u l.1) l.2 + G.A σ (G.v l.1) l.2‖^2/2) := by
  simp only [Graph.exterior, sum_add_distrib, Graph.H, exchange, Fintype.sum_prod_type,
    sum_neg_distrib, sub_eq_add_neg]

theorem density_split (q : Base N V E) :
    G.density q =
      Real.exp (∑ e, G.exterior q.1 e) / LeeYang.partition G.H *
        (∏ l, Normal.pdf G.β 0 (q.2 l)) * ∏ i, align G q i := by
  unfold Graph.density
  simp_rw [pdf_split G q]
  rw [prod_mul_distrib, prod_mul_distrib, prod_sides, ← Real.exp_sum, exterior_sum, Real.exp_add]
  ring

theorem core_eq (r : History N V E m) (θ : Frame V E m → Circle) :
    G.density (G.film r θ).1 =
      core G r * ∏ i, align G (G.film r θ).1 i := by
  have he (e : E) : G.exterior (G.film r θ).1.1 e = G.exterior r.1.1 e :=
    exterior_pose G r.1.1 (fun q i => θ (q,.inl (.inl i))) e
  have hp (l : Center E) :
      Normal.pdf G.β 0 ((G.film r θ).1.2 l) = Normal.pdf G.β 0 (r.1.2 l) := by
    rw [Normal.pdf, Normal.pdf, sub_zero, sub_zero, norm_center_film, Complex.norm_real,
      Real.norm_eq_abs]
  rw [density_split, core]
  simp only [he, hp]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Film
end
