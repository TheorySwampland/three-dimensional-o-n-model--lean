module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Branch.Bound
public import UniqueCFT.Analysis.Rigidity.Approx.RealizeAnalytic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic.Positivity

/-! Assemble the real parts of the scalar representatives in the
supremum norm on all graph labels and positions. The estimate on the
homogeneous layers is independent of the number of labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Extension

open MvPowerSeries BoundedContinuousFunction
open UniqueCFT.Rigidity.Approx
open scoped ENNReal Topology

variable {ι : Type} [Fintype ι] {Ω : Type*} {q : Ω → MvPowerSeries ι ℂ}
    {K D r : ℝ}

theorem bound (hK : 0 < K) (hD : 0 < D)
    (hq : ∀ w d, ‖coeff d (q w)‖ ≤ K * D^d.degree) :
    ∃ r > (0:ℝ), ∃ B ≥ (0:ℝ), ∀ w, Bound (q w) Finsupp.degree r B := by
  let p : MvPowerSeries ι ℂ := fun d => (K * D^d.degree : ℝ)
  have he (d) : ‖coeff d p‖ = K * D^d.degree :=
    Complex.norm_real _ |>.trans (Real.norm_of_nonneg (by positivity))
  have hp : Conv p := Branch.conv_of_estimate one_pos hK.le hD fun d =>
    by rw [he,one_pow,mul_one]
  obtain ⟨r,hr,B,hb⟩ := hp
  refine ⟨r,hr,B,hb.nonneg,fun w t => le_trans ?_ (hb t)⟩
  refine Finset.sum_le_sum fun d _ => ?_
  rw [he]
  exact mul_le_mul_of_nonneg_right (hq w d) (pow_nonneg hr.le _)

variable [TopologicalSpace Ω] [DiscreteTopology Ω]

private theorem layer {n : ℕ} (g : Ω → ContinuousMultilinearMap ℝ
    (fun _ : Fin n => ι → ℝ) ℂ) (hK : 0 ≤ K) (hg : ∀ w, ‖g w‖ ≤ K) :
    ∃ f : ContinuousMultilinearMap ℝ (fun _ : Fin n => ι → ℝ) (Ω →ᵇ ℝ),
      ‖f‖ ≤ K ∧ ∀ x w, f x w = (g w x).re := by
  have h (x : Fin n → ι → ℝ) (w) : ‖(g w x).re‖ ≤ K * ∏ i, ‖x i‖ :=
    (Complex.abs_re_le_norm _).trans ((g w).le_of_opNorm_le (hg w) x)
  let f (x : Fin n → ι → ℝ) : Ω →ᵇ ℝ :=
    ofNormedAddCommGroupDiscrete (fun w => (g w x).re) _ (h x)
  have ha (x) (i : Fin n) (u v : ι → ℝ) :
      f (Function.update x i (u+v)) = f (Function.update x i u) + f (Function.update x i v) := by
    ext w
    exact congrArg Complex.re ((g w).map_update_add _ _ _ _)
  have hs (x) (i : Fin n) (c : ℝ) (u : ι → ℝ) :
      f (Function.update x i (c • u)) = c • f (Function.update x i u) := by
    ext w
    exact (congrArg Complex.reCLM ((g w).map_update_smul x i c u)).trans
      (map_smul Complex.reCLM c _)
  let L : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => ι → ℝ) (Ω →ᵇ ℝ) :=
    MultilinearMap.mk' f ha hs
  have hb (x) : ‖L x‖ ≤ K * ∏ i, ‖x i‖ :=
    (BoundedContinuousFunction.norm_le (by positivity)).mpr (h x)
  exact ⟨L.mkContinuous K hb,ContinuousMultilinearMap.opNorm_le_bound hK hb,fun _ _ => rfl⟩

theorem assemble (hr : 0 < r) (hK : 0 ≤ K) (hq : ∀ w, Bound (q w) Finsupp.degree r K) :
    ∃ p : FormalMultilinearSeries ℝ (ι → ℝ) (Ω →ᵇ ℝ), 0 < p.radius ∧
      ∀ w, ∀ᶠ x in 𝓝 0, p.sum x w = (eval (q w) x).re := by
  have hb (n) (w) : ‖layers (q w) n‖ ≤ K / r^n :=
    (le_div_iff₀ (pow_pos hr _)).mpr ((hq w).layers_bound hr.le n)
  choose p hp he using fun n => layer (fun w => layers (q w) n) (by positivity) (hb n)
  have hh (n) : ‖p n‖ * r^n ≤ K := (le_div_iff₀ (pow_pos hr n)).mp (hp n)
  let u : FormalMultilinearSeries ℝ (ι → ℝ) (Ω →ᵇ ℝ) := p
  let s : NNReal := ⟨r,hr.le⟩
  have hs : 0 < s := hr
  have hu : 0 < u.radius := (ENNReal.coe_pos.mpr hs).trans_le (u.le_radius_of_bound K hh)
  refine ⟨u,hu,fun w => ?_⟩
  let L : (Ω →ᵇ ℝ) →L[ℝ] ℝ := evalCLM ℝ w
  have hc : Conv (q w) := ⟨r,hr,K,hq w⟩
  have h₁ := L.comp_hasFPowerSeriesOnBall (u.hasFPowerSeriesOnBall hu)
  obtain ⟨_,ht⟩ := hc.expansion
  have h₂ := Complex.reCLM.comp_hasFPowerSeriesOnBall ht
  have heq : L.compFormalMultilinearSeries u =
      Complex.reCLM.compFormalMultilinearSeries (layers (q w)) := by
    funext n
    ext x
    exact he n x w
  rw [heq] at h₁
  filter_upwards [h₁.eventually_hasSum_sub,h₂.eventually_hasSum_sub] with x hx hy
  exact hx.unique hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Extension
end
