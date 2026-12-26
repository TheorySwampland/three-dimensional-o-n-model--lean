module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood.Radius
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint.Aggregate

/-! A perturbation of the radii on just one branch gives close angular
tables without any lower bound on the terminal strength. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side corner)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R d : ℝ}

def radii (z : Path N V E m) (i : Side E) (j : Fin m) := ‖z.2 (i,true) j‖

variable (G : Graph N V E) {x y : Path N V E m} {i : Side E}

theorem amp_le (q : Base N V E) (hi : ‖q.2 (i.1,true)‖ ≤ C) : G.amp q true i ≤ C := by
  rw [Graph.amp, Graph.drift, norm_mul, Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Endpoint.vertex_le G q (i,true))).trans hi

theorem terminal_eq (x : Path N V E m) (i : Side E) :
    G.k x true i = G.amp x.1 true i * Polar.last (radii x i) := rfl

theorem rate_eq (x : Path N V E m) (Δ : ℝ) (i : Side E) (j : Fin m) :
    innerRate Δ x true (i,j) = Polar.rate Δ (radii x i) j := rfl

theorem k_bound (hi : ‖x.1.2 (i.1,true)‖ ≤ C) (hx : safe (radii x i)) :
    G.k x true i ≤ 2*C := by
  rw [terminal_eq, mul_comm]
  exact mul_le_mul hx.last.2 (amp_le G _ hi) (norm_nonneg _) zero_le_two

theorem k_close (h : x.1 = y.1) (hy : safe (radii y i)) (hd : 0 ≤ d)
    (hxy : ∀ j, |radii x i j - radii y i j| ≤ d) :
    G.k x true i ≤ G.k y true i * Real.exp (2*d) := by
  rw [terminal_eq, terminal_eq, h, mul_assoc]
  exact mul_le_mul_of_nonneg_left (last_le hy hd hxy) (norm_nonneg _)

theorem close_paths (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ 1) (h : x.1 = y.1)
    (hrest : ∀ l, l ≠ i → radii x l = radii y l)
    (hx : safe (radii x i)) (hy : safe (radii y i)) (hd : 0 ≤ d)
    (hxy : ∀ j, |radii x i j - radii y i j| ≤ d) :
    Close Δ d i (G.k x true) (G.k y true) (innerRate Δ x true) (innerRate Δ y true) where
  step := hΔ
  length := hm
  distance := hd
  hk := Lifted.k_nonneg _ _ _
  hk' := Lifted.k_nonneg _ _ _
  hc := Lifted.rate_nonneg hΔ _ _
  hc' := Lifted.rate_nonneg hΔ _ _
  first := k_close G h hy hd hxy
  second := k_close G h.symm hx hd fun j => (abs_sub_comm _ _).trans_le (hxy j)
  same := fun l hl => by rw [terminal_eq, terminal_eq, hrest l hl, h]
  sameRate := fun l hl j => by rw [rate_eq, rate_eq, hrest l hl]
  lower := hx.lower hΔ
  lower' := hy.lower hΔ
  near := rate_close hx hy hΔ hd hxy

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood
end
