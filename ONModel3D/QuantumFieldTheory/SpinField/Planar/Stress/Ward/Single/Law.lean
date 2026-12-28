module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Cutoff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Law.Definition

/-! A finite number of magnetic slots may lie inside a single local
contour. The enclosed conformal actions add with their individual weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff

namespace WardFlux.Single

open QFTInfra.CFT Insertion.Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B t : ℝ}

open Fixed.Construction.Response (integrable_weight)
open Fixed.Gap

variable {n k : ℕ} {K₀ : Kernel 2} {y : Config 2 n} {V : Point 2 → Point 2}
  {g : Point 2 → ℝ} {c : Fin n → ℝ} {i : Fin n}

theorem mode_germ (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2)
    (b : Fin 3) {f u : Point 2 → ℝ} (he : f =ᶠ[𝓝 (y i)] u) :
    ∀ᶠ k in atTop, mode G l k y i b f = mode G l k y i b u := by
  obtain ⟨r,hr,ht⟩ := Metric.eventually_nhds_iff.mp he
  have hw : Tendsto (fun k => 2 * width k) atTop (𝓝 0) := by
    simpa only [mul_zero] using width_tendsto.const_mul 2
  filter_upwards [hw.eventually_lt_const hr] with m hm
  refine congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun z => ?_))
  by_cases hz : z ∈ tsupport (traction G l m y i b)
  · have hd := (gate_derivative_support m (y i) (traction_support _ _ _ _ _ _ hz)).1
    exact congrArg (traction G l m y i b z * ·)
      (ht ((Metric.mem_closedBall.mp hd).trans_lt hm))
  simp only [image_eq_zero_of_notMem_tsupport hz, zero_mul]

theorem captures_velocity (hc : Captures g y i) (hV : ContDiff ℝ ∞ V) :
    ∃ v : Fin 3 → RealTest, ∀ b, (fun z => V z b) =ᶠ[𝓝 (y i)] ⇑(v b) := by
  have he (b : Fin 3) : ContDiff ℝ ∞ (fun z => g z * V z b) :=
    hc.smooth.mul ((contDiff_apply ℝ _ b).comp hV)
  have hh (b : Fin 3) : HasCompactSupport (fun z => g z * V z b) := hc.compact.mul_right
  refine ⟨fun b => (hh b).toSchwartzMap (he b), fun b => ?_⟩
  filter_upwards [hc.local_eq i] with z hz
  change V z b = g z * V z b
  rw [hz, ite_eq_left rfl, one_mul]

theorem component_sum (Δ : ℝ) (S : Config 2 n → ℝ)
    {v : Fin 3 → RealTest} (he : ∀ b, (fun z => V z b) =ᶠ[𝓝 (y i)] ⇑(v b)) :
    (∑ b, componentAction Δ S i b (v b) y) = localAction Δ S y V i := by
  have hv : Pi.single i (V (y i)) =
      ∑ b, v b (y i) • StressTensor.IsingIII.WardCharge.direction i b := by
    funext a b
    simp only [StressTensor.IsingIII.WardCharge.direction, ← Pi.single_smul, smul_eq_mul,
      mul_one, Finset.sum_apply]
    simp [Pi.single_apply, ite_apply, ← (he _).eq_of_nhds]
  have hd (b) : wardPartial ℝ b (v b) (y i) = jac V (y i) b b := by
    rw [wardPartial_apply, ← (he b).fderiv_eq]
    rfl
  simp only [componentAction, localAction, hv, hd, map_sum, map_smul, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

theorem Fields.isolated (hg : Fields G) (ha : AffineLimit G K₀ Δ)
    (hq : QuadraticLimit G) (l : Fin n → Fin 2) (hy : Function.Injective y)
    (hV : ContDiff ℝ ∞ V) (hk : Killing V) (hc : Captures g y i) :
    localCharge G l y V g = localAction Δ (K₀ n l) y V i := by
  obtain ⟨v, hv⟩ := captures_velocity hc hV
  have hm := ShellLimit.sum fun b : Fin 3 => hg.mode_limit ha hq l i b (v b)
  rw [← component_sum Δ (K₀ n l) hv]
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (hm.point y hy)
  filter_upwards [apart_at hy, eventually_all.mpr (fun b => mode_germ (y := y) (i := i) G l b (hv b))] with m ht he
  rw [hg.extract l hV hk ht hc]
  exact Finset.sum_congr rfl fun b _ => he b

theorem Fields.bundle (hg : Fields G) (l : Fin n → Fin 2)
    (hy : Function.Injective y) (hV : ContDiff ℝ ∞ V) (hk : Killing V)
    (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (he : ∀ i, g =ᶠ[𝓝 (y i)] fun _ => c i)
    {u : Fin n → Point 2 → ℝ} (hu : ∀ i, Captures (u i) y i) :
    localCharge G l y V g = ∑ i, c i * localCharge G l y V (u i) := by
  let f := fun z => ∑ i, c i * u i z
  have hf : ContDiff ℝ ∞ f := ContDiff.sum fun i _ => contDiff_const.mul (hu i).smooth
  have hb : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion (fun i => show IsCompact (tsupport (u i)) from (hu i).compact)) fun z hz => ?_
    by_contra hn
    exact hz (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _
      (image_eq_zero_of_notMem_tsupport (fun hi => hn (Set.mem_iUnion.mpr ⟨i,hi⟩))))
  have hd : ∀ z ∈ tsupport (g - f), Function.Injective (Fin.cons z y) := by
    intro z hz
    refine Fin.cons_injective_iff.mpr ⟨?_,hy⟩
    rintro ⟨j,rfl⟩
    have h₀ : g - f =ᶠ[𝓝 (y j)] 0 := by
      filter_upwards [he j, eventually_all.mpr (fun i => (hu i).local_eq j)] with t ht ht'
      simp only [Pi.sub_apply, ht, f, ht', mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_self, Pi.zero_apply]
    exact notMem_tsupport_iff_eventuallyEq.mpr h₀ hz
  have h₀ := hg.local_zero l hV hk (hs.sub hf) (hc.sub hb) hd
  let A := fun (w : Point 2 → ℝ) z => ∑ a, current G l y V a z * fderiv ℝ w z (axis a)
  have hi : Integrable (A (g - f)) := by
    refine integrable_finsetSum _ fun a _ => integrable_weight
      (((hs.sub hf).continuous_fderiv (by simp)).clm_apply continuous_const)
      ((hc.sub hb).fderiv_apply ℝ (axis a)) ?_
    exact fun z hz => (hg.current_smooth l (hd z
      (tsupport_fderiv_apply_subset ℝ (axis a) hz)) hV a).continuousAt
  have ht (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (fun z => c i * A (u i) z) :=
    (hg.local_integrable l hy (hu i) hV).const_mul (c i)
  have ha : A g = fun z => A (g - f) z + ∑ i, c i * A (u i) z := by
    funext z
    have hu' (i : Fin n) := (hu i).smooth.differentiable (by simp) z
    have hd' : fderiv ℝ f z = ∑ i, c i • fderiv ℝ (u i) z := by
      unfold f
      rw [fderiv_fun_sum (A := fun i t => c i * u i t)
        (fun i _ => (hu' i).const_mul _)]
      exact Finset.sum_congr rfl fun i _ => fderiv_const_mul (hu' i) _
    simp only [A, fderiv_sub (hs.differentiable (by simp) z) (hf.differentiable (by simp) z),
      hd', sub_apply, sum_apply, smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum]
    have cancel (a b c : ℝ) (he : b = c) : a = a - b + c := by rw [he, sub_add_cancel]
    apply cancel
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  change (∫ z, A (g - f) z) = 0 at h₀
  change (∫ z, A g z) = ∑ i, c i * ∫ z, A (u i) z
  rw [ha, integral_add hi (integrable_finsetSum _ ht), h₀, zero_add, integral_finsetSum _ ht]
  exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _

theorem Fields.localLaw (hg : Fields G) (ha : AffineLimit G K₀ Δ)
    (hq : QuadraticLimit G) : LocalLaw G K₀ Δ := by
  intro m l y V g c hy hV hk hs hc he
  obtain ⟨j, hj⟩ := (apart_at hy).exists
  rw [hg.bundle l hy hV hk hs hc he (apart_bell hj)]
  exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·)
    (hg.isolated ha hq l hy hV hk (apart_bell hj i))

theorem LocalLaw.isolated (hw : LocalLaw G K₀ Δ)
    (l : Fin n → Fin 2) (hy : Function.Injective y)
    (hV : ContDiff ℝ ∞ V) (hk : Killing V) (hc : Captures g y i) :
    localCharge G l y V g = localAction Δ (K₀ n l) y V i := by
  rw [hw l hy hV hk hc.smooth hc.compact hc.local_eq]
  simp [ite_mul]

theorem localAction_special (Δ : ℝ) (S : Config 2 n → ℝ) (y : Config 2 n) (i : Fin n)
    (a : Fin 3) :
    localAction Δ S y (fun z => specialField z a) i = Visitor.legAction Δ S y i a := by
  have he (z : Point 2) (b : Fin 3) :
      jac (fun z => specialField z a) z b b = 2 * z a := by
    simp only [jac_special, specialFrame, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, ite_true]
    ring
  simp only [localAction, Visitor.legAction, he, Fin.sum_univ_three]
  ring

open Shear.Single (ordered)

theorem LocalLaw.leg (hw : LocalLaw (ordered K₀ Δ B) K₀ Δ)
    (hg : Fields (ordered K₀ Δ B)) :
    Visitor.LegLaw Δ K₀ (Visitor.pure K₀ Δ B) := by
  intro m l y hy i a g p r _ hs he hf
  rw [localFlux_eq hg l hy, hw.isolated l hy (special_smooth a)
    (Killing.special a) (captures_test hs he hf), localAction_special]

end WardFlux.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
