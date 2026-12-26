module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch.Order

/-! Suppose the first root has multiplicity m+1 and no admissible
perturbation can lower it. Its derivatives of orders m and m−1 then
share a graph. In an affine limit this contradicts the first nonzero
derivative unless m is zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch

open Filter
open scoped Topology

variable {ι : Type*} {L : Filter ι} [L.NeBot] {F : ι → Family}
  {z : ℂ} {f g : ℂ → ℂ} {m : ℕ}

private theorem diff_iter (hf : Differentiable ℂ f) (j : ℕ) :
    Differentiable ℂ (iteratedDeriv j f) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem simple (he : ∀ i, Entire (F i)) (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hz : ∀ j ≤ m, iteratedDeriv j f z = 0) (hne : iteratedDeriv (m+1) f z ≠ 0)
    (hgn : iteratedDeriv m g z ≠ 0)
    (hb : ∀ i, jet m (F i) (z,0) = 0)
    (ht : TendstoLocallyUniformly F (affine f g) L)
    (hm : ∀ i, Meets (jet m (F i)) (jet (m-1) (F i)) z) : m = 0 := by
  by_contra hn
  have hd (k : ℕ) := jet_tendsto he (entire_affine hf hg) ht k
  simp only [jet_affine hf hg] at hd
  have hu := affine_limit (fun i => (he i).jet m) (fun i => (he i).jet (m-1))
    (diff_iter hf m) (diff_iter hg m) (hz m le_rfl) hgn hb (hd m) (hd (m-1)) hm
  refine order_contradiction hf hg (Nat.one_le_iff_ne_zero.mpr hn) hz hne hgn ?_
  filter_upwards [(diff_iter hg m).continuous.continuousAt.eventually_ne hgn] with w hw
  have hh := hu w hw
  simp only [affine, div_mul_eq_mul_div, neg_mul, neg_div, ← sub_eq_add_neg, sub_eq_zero] at hh
  exact (eq_div_iff hw).mp hh

theorem affine_identity {a b : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (ha : Differentiable ℂ a) (hb : Differentiable ℂ b) (hz : g z ≠ 0)
    (h : ∀ w, g w ≠ 0 → affine a b (w, -f w / g w) = 0) :
    ∀ w, a w * g w = f w * b w := by
  have he : (fun w => a w * g w) = fun w => f w * b w := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (fun w _ => (ha.mul hg).analyticAt w)
      (fun w _ => (hf.mul hb).analyticAt w) (z₀ := z) ?_
    filter_upwards [hg.continuous.continuousAt.eventually_ne hz] with w hw
    have hh := h w hw
    simp only [affine, div_mul_eq_mul_div, neg_mul, neg_div, ← sub_eq_add_neg, sub_eq_zero] at hh
    exact (eq_div_iff hw).mp hh
  exact congrFun he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch
