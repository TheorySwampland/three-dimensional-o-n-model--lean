module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Density
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Square
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Bound

/-! The quotient of angular averages is the conditional expectation of the
circle system in the hidden plane, center-kernel/projection.md, lines 22–40.
The conditional drift is the reduced field term minus the conditional
magnetization against the reduced divergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Plane (bracket magnet split triple place)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ} {B ψ : Poly I N}

omit [DecidableEq I] in
theorem condition_eq (hab : a ≠ b) (hB : B ∈ visible I a b) (F : C(I → Spin N, ℝ))
    (σ : I → Spin N) : condition hab (act a u v J h B) F σ =
      bracket a b u v J h σ (fun x => F (place hab σ x)) := by
  let c := Real.exp (Plane.visibleExchange a b u v J σ + ev B σ)
  have hc : c ≠ 0 := (Real.exp_pos _).ne'
  have hw (x : I → Circle) : Real.exp (ev (act a u v J h B) (place hab σ x)) =
      c * XY.angleWeight (Plane.charge u v) (Plane.coupling a b u v J h σ) 1 x := by
    rw [ev_act, Plane.exp_energy_place hab (visible_ev hab hB)]
  change (∫ x, Real.exp (ev (act a u v J h B) (place hab σ x)) ∂XY.product I)⁻¹ *
    (∫ x, F (place hab σ x) * Real.exp (ev (act a u v J h B) (place hab σ x)) ∂XY.product I) = _
  simp only [hw, mul_left_comm _ c, integral_const_mul]
  rw [bracket, XY.angleAverage, XY.partition, mul_inv_rev, div_eq_inv_mul]
  generalize (∫ x, XY.angleWeight (Plane.charge u v) (Plane.coupling a b u v J h σ) 1 x
    ∂XY.product I)⁻¹ = P
  rw [mul_comm P, mul_assoc c⁻¹, mul_inv_cancel_left₀ hc]

omit [DecidableEq I] in
theorem condition_first (hab : a ≠ b) (hB : B ∈ visible I a b) (i : I) (σ : I → Spin N) :
    condition hab (act a u v J h B) (evC (X (i, a))) σ = magnet a b u v J h σ i := by
  rw [condition_eq hab hB, magnet, ← Plane.bracket_const_mul]
  refine congrArg _ (funext fun x => ?_)
  rw [evC_apply, ev_X, Plane.place_first]

omit [DecidableEq I] in
theorem condition_pairing (hab : a ≠ b) (hB : B ∈ visible I a b) (i j : I) (σ : I → Spin N) :
    condition hab (act a u v J h B) (evC (pairing a b i j)) σ = split a b u v J h σ i j := by
  rw [condition_eq hab hB, split, ← Plane.bracket_const_mul]
  refine congrArg _ (funext fun x => ?_)
  rw [evC_apply, pairing, ev_sub, ev_mul, ev_mul]
  simp only [ev_X, Plane.place_first, Plane.place_second]
  rw [XY.real_mul]
  ring

omit [DecidableEq I] in
theorem condition_triple (hab : a ≠ b) (hB : B ∈ visible I a b) (i k j : I) (σ : I → Spin N) :
    condition hab (act a u v J h B) (evC (X (i, a) * X (k, b) * X (j, b))) σ =
      triple a b u v J h σ i k j := by
  rw [condition_eq hab hB, triple, ← Plane.bracket_const_mul]
  refine congrArg _ (funext fun x => ?_)
  rw [evC_apply, ev_mul, ev_mul]
  simp only [ev_X, Plane.place_first, Plane.place_second]
  ring

omit [DecidableEq I] in
theorem condition_mul (hab : a ≠ b) (S : Poly I N) {G : C(I → Spin N, ℝ)}
    (hG : Plane.Visible hab G) (F : C(I → Spin N, ℝ)) :
    condition hab S (G * F) = G * condition hab S F := by
  rw [condition, mul_assoc, averageC_mul hab hG, condition, mul_left_comm]

omit [DecidableEq I] in
theorem condition_visible (hab : a ≠ b) (S : Poly I N) {q : Poly I N} (hq : q ∈ visible I a b) :
    condition hab S (evC q) = evC q := by
  have h1 : condition hab S 1 = 1 := by
    rw [condition, one_mul, reciprocal_mul]
  have h := condition_mul hab S (G := evC q) (visible_ev hab hq) 1
  rwa [h1, mul_one] at h

/-- The drift in terms of the reduced field. -/
theorem drift_eq (hB : B ∈ visible I a b) (hψ : ψ ∈ visible I a b) :
    drift a b (act a u v J h B) ψ = charge a b h (fun i k => pderiv (i, k) ψ) -
      ∑ i, X (i, a) * reduced a b u v J B (fun i k => pderiv (i, k) ψ) i := by
  let S := act a u v J h B
  let w : I → Fin N → Poly I N := fun i k => pderiv (i, k) ψ
  have hd (i : I) : pderiv (i, a) S = C (h i) * 1 + ∑ e, C (J e) *
      ((if u e = i then X (v e, a) else 0) + if v e = i then X (u e, a) else 0) := by
    rw [pderiv_act, ite_eq_left rfl, (hB i).1]
    ring
  have ha := sum_reduced (a := a) (b := b) u v J h B w (fun i => X (i, a)) 1
  simp only [← hd] at ha
  rw [one_mul] at ha
  rw [drift, ← neg_sub, neg_inj, ← ha]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k hk => ?_
  have hk' := (mem_outside.mp hk).1.symm
  rw [rot_single hk' i S, rot_visible hk' i (visible_pderiv hψ (i, k) i).1]
  ring

theorem flux_eq (hab : a ≠ b) (hB : B ∈ visible I a b) (hψ : ψ ∈ visible I a b)
    (σ : I → Spin N) : flux hab (act a u v J h B) ψ σ =
      ev (charge a b h (fun i k => pderiv (i, k) ψ)) σ -
        ∑ i, magnet a b u v J h σ i *
          ev (reduced a b u v J B (fun i k => pderiv (i, k) ψ) i) σ := by
  have hw (i : I) (k : Fin N) : pderiv (i, k) ψ ∈ visible I a b := visible_pderiv hψ _
  let S := act a u v J h B
  let g := reduced a b u v J B (fun i k => pderiv (i, k) ψ)
  have hL : flux hab S ψ = conditionL hab S (evC (charge a b h (fun i k => pderiv (i, k) ψ)) -
      ∑ i, evC (g i) * evC (X (i, a))) := by
    rw [flux, drift_eq hB hψ, map_sub, map_sum]
    simp only [map_mul, mul_comm (evC (X (_, a)))]
    rfl
  have hg (i : I) : conditionL hab S (evC (g i) * evC (X (i, a))) =
      evC (g i) * condition hab S (evC (X (i, a))) :=
    condition_mul hab S (visible_ev hab (reduced_visible hB hw i)) _
  rw [hL, map_sub, map_sum, show conditionL hab S (evC (charge a b h fun i k => pderiv (i, k) ψ)) =
    _ from condition_visible hab S (charge_visible hw)]
  simp only [hg, ContinuousMap.sub_apply, ContinuousMap.sum_apply, ContinuousMap.mul_apply]
  rw [evC_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [condition_first hab hB, mul_comm]
    rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection
end
