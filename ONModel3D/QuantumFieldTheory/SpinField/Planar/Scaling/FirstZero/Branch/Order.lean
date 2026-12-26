module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch.Definition

/-! The first nonzero derivative records the finite order of the
radial zero. Two differentiations of the product identity rule out
a common branch with the adjacent order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch

open Filter
open scoped Topology

def order (f : ℂ → ℂ) (z : ℂ) : ℕ := analyticOrderNatAt f z

theorem order_spec {f : ℂ → ℂ} {z : ℂ} (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0)
    (hz : f z = 0) : 0 < order f z ∧ (∀ j < order f z, iteratedDeriv j f z = 0) ∧
      iteratedDeriv (order f z) f z ≠ 0 := by
  have ht : analyticOrderAt f z ≠ ⊤ := by
    rw [Ne, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z hf.analyticAt]
    exact fun h => h0 (congrFun h 0)
  exact ⟨ENat.toNat_pos ((hf.analyticAt z).analyticOrderAt_ne_zero.mpr hz) ht,
    (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hf.analyticAt z)).mp
      (ENat.natCast_toNat ht).symm⟩

private theorem smooth {f : ℂ → ℂ} (hf : Differentiable ℂ f) (j : ℕ) :
    Differentiable ℂ (iteratedDeriv j f) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem order_contradiction {f g : ℂ → ℂ} {z : ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ j ≤ m, iteratedDeriv j f z = 0) (hne : iteratedDeriv (m+1) f z ≠ 0)
    (hgn : iteratedDeriv m g z ≠ 0)
    (he : ∀ᶠ w in 𝓝 z, iteratedDeriv (m-1) f w * iteratedDeriv m g w =
      iteratedDeriv m f w * iteratedDeriv (m-1) g w) : False := by
  change (fun w => iteratedDeriv (m-1) f w * iteratedDeriv m g w) =ᶠ[𝓝 z]
    (fun w => iteratedDeriv m f w * iteratedDeriv (m-1) g w) at he
  have h₁ : (fun w => iteratedDeriv (m-1) f w * iteratedDeriv (m+1) g w) =ᶠ[𝓝 z]
      (fun w => iteratedDeriv (m+1) f w * iteratedDeriv (m-1) g w) := by
    filter_upwards [he.deriv] with w hw
    rw [deriv_fun_mul (smooth hf _ w) (smooth hg _ w),
      deriv_fun_mul (smooth hf _ w) (smooth hg _ w)] at hw
    simp only [← iteratedDeriv_succ, Nat.sub_add_cancel hm] at hw
    exact add_left_cancel (hw.trans (add_comm _ _))
  have h₀ : iteratedDeriv (m-1) g z = 0 := by
    have hw := h₁.eq_of_nhds
    rw [h _ (Nat.sub_le _ _), zero_mul] at hw
    exact (mul_eq_zero.mp hw.symm).resolve_left hne
  have hw := h₁.deriv_eq
  rw [deriv_fun_mul (smooth hf _ z) (smooth hg _ z),
    deriv_fun_mul (smooth hf _ z) (smooth hg _ z)] at hw
  simp only [← iteratedDeriv_succ, Nat.sub_add_cancel hm, h _ (Nat.sub_le _ _), h m le_rfl,
    h₀, zero_mul, mul_zero, add_zero, zero_add] at hw
  exact mul_ne_zero hne hgn hw.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch
end
