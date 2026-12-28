module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Polar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Dominated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Affine

/-! Single-stress estimates for the linear and quadratic moments of the shell.
These determine the Ward action for any compactly supported velocity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff

namespace WardFlux.Single

open QFTInfra.CFT
open Critical.Interaction hiding radius
open Fixed.Construction.Response (continuous_weight)

variable {n k : ℕ} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {K : Kernel 2}
    {x : Point 2} {y : Config 2 n} {i : Fin n}

namespace Fields

theorem evaluation_support {f : Point 2 → Point 2 →L[ℝ] ℝ} (v : Point 2) :
    tsupport (fun z => f z v) ⊆ tsupport f :=
  closure_mono (show Function.support (fun z => f z v) ⊆ Function.support f from
    fun _ hz h0 => hz (congrArg (fun L : Point 2 →L[ℝ] ℝ => L v) h0))

theorem traction_from_support (hg : Fields G)
    (h : ∀ z ∈ tsupport (fderiv ℝ (gate k (y i))), Function.Injective (Fin.cons z y))
    (l : Fin n → Fin 2) (b : Fin 3) : Continuous (traction G l k y i b) := by
  refine continuous_finsetSum _ fun a _ => continuous_weight
    (((gate_smooth k (y i)).continuous_fderiv (by simp)).clm_apply continuous_const) ?_
  intro z hz
  exact (hg.entry_smooth l (h _ (evaluation_support (Pi.single a 1) hz)) a b).continuousAt

theorem traction_integrable (hg : Fields G) (h : Apart k y)
    (l : Fin n → Fin 2) (i : Fin n) (b : Fin 3) {u : Point 2 → ℝ} (hu : Continuous u) :
    Integrable (fun x => traction G l k y i b x * u x) :=
  ((hg.traction_from_support (fun _ hz => h.distinct i hz) l b).mul hu).integrable_of_hasCompactSupport
    (traction_compact G l k y i b).mul_right

theorem affine_continuous (hg : Fields G) (h : Apart k y)
    (l : Fin n → Fin 2) (i : Fin n) (a b : Fin 3) :
    Continuous (affineDensity G l y i a b k) := by
  rw [funext (affineDensity_eq G l y i a b k)]
  have hc : Continuous (traction G l k y i b) :=
    hg.traction_from_support (fun _ hz => h.distinct i hz) l b
  fun_prop

theorem first (hg : Fields G) (hl : Leading G K Δ) (hc : UnitControl G)
    (l : Fin n → Fin 2) (i : Fin n) (a b : Fin 3) :
    ShellLimit (affine G l i a b) (fun y => if a = b then Δ/3 * K n l y else 0) := by
  constructor
  · intro y hy
    obtain ⟨F, hi, hF⟩ := hc n l i a b {y} isCompact_singleton
      (by simpa only [Set.mem_singleton_iff, forall_eq] using hy)
    let f := fun u : Point 2 => K n l y * (shellProfile Δ (radius u) * u b * u a)
    have ht : Tendsto (fun k => ∫ u, affineDensity G l y i a b k u) atTop
        (𝓝 (∫ u, f u)) := by
      refine tendsto_integral_filter_of_dominated_convergence F ?_ ?_ hi
        (ae_of_all _ (affineDensity_tendsto hl hg.stress l hy i a b))
      · exact (apart_at hy).mono fun _ h => (hg.affine_continuous h l i a b).aestronglyMeasurable
      exact hF.mono fun _ h => ae_of_all _ (h y rfl)
    unfold f at ht
    rw [integral_const_mul] at ht
    have hb : (if a = b then Δ/3 * K n l y else 0) = K n l y * firstCoefficient Δ a b := by
      by_cases he : a = b
      · rw [he, ite_eq_left rfl, diagonal, mul_comm]
      rw [ite_eq_right he, firstCoefficient_off Δ he, mul_zero]
    rw [hb]
    simp only [affine_integral, firstCoefficient, moment2, mul_neg]
    exact ht.neg
  intro L hL hd
  obtain ⟨F, hi, hF⟩ := hc n l i a b L hL hd
  refine ⟨∫ u, F u, ?_⟩
  filter_upwards [hF] with k hk y hy
  rw [affine_integral, norm_neg]
  exact norm_integral_le_of_norm_le hi (ae_of_all _ (hk y hy))

end Fields

end WardFlux.Single

namespace WardFlux.Single

open QFTInfra.CFT
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B t : ℝ}

variable {n k : ℕ} {K₀ : Kernel 2} {y : Config 2 n}

namespace Fields

theorem mode_add (hg : Fields G) (h : Apart k y)
    (l : Fin n → Fin 2) (i : Fin n) (b : Fin 3)
    {u w : Point 2 → ℝ} (hu : Continuous u) (hw : Continuous w) :
    mode G l k y i b (u + w) = mode G l k y i b u + mode G l k y i b w := by
  simp only [mode, Pi.add_apply, mul_add,
    integral_add (traction_integrable hg h l i b hu) (traction_integrable hg h l i b hw),
    neg_add]

theorem charge_eq_sum (hg : Fields G) (h : Apart k y)
    (l : Fin n → Fin 2) (v : Fin 3 → RealTest) :
    charge G l v k y = ∑ i : Fin n, ∑ b : Fin 3, mode G l k y i b (v b) := by
  have he (x : Point 2) (b : Fin 3) :
      (∑ a : Fin 3, entry G l y a b x *
        fderiv ℝ (fun z => collisionMask n k (Fin.cons z y)) x (Pi.single a 1)) * v b x =
      ∑ i : Fin n, traction G l k y i b x * v b x := by
    simp only [h.mask_derivative, sum_apply, Finset.mul_sum, traction, ← Finset.sum_mul]
    rw [Finset.sum_comm]
  have hi (i : Fin n) (b : Fin 3) := traction_integrable hg h l i b (v b).continuous
  simp only [charge, boundary, he, mode]
  rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ fun i _ => hi i b)]
  simp only [Finset.sum_neg_distrib]
  refine congrArg Neg.neg ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => integral_finsetSum _ fun i _ => hi i b

private theorem mode_sum (hg : Fields G) (h : Apart k y)
    (l : Fin n → Fin 2) (i : Fin n) (b : Fin 3) (u : Fin 3 → Point 2 → ℝ)
    (hu : ∀ a, Continuous (u a)) :
    mode G l k y i b (fun x => ∑ a, u a x) = ∑ a, mode G l k y i b (u a) := by
  simp only [mode, Finset.mul_sum, Finset.sum_neg_distrib]
  rw [integral_finsetSum _ (fun a _ => traction_integrable hg h l i b (hu a))]

theorem mode_taylor (hg : Fields G) (h : Apart k y)
    (l : Fin n → Fin 2) (i : Fin n) (b : Fin 3) (u : RealTest) :
    mode G l k y i b u =
      u (y i) * translation G l i b k y +
        (∑ a : Fin 3, wardPartial ℝ a u (y i) * affine G l i a b k y) +
        mode G l k y i b (rest u (y i)) := by
  let U (a : Fin 3) (x : Point 2) := wardPartial ℝ a u (y i) * (x-y i) a
  have hU (a : Fin 3) : Continuous (U a) :=
    continuous_const.mul ((continuous_apply a).comp (continuous_id.sub continuous_const))
  have he : ⇑u = (fun _ => u (y i) * (1 : ℝ)) + (fun x => ∑ a, U a x) + rest u (y i) := by
    funext x
    have hsum : (∑ a, U a x) = fderiv ℝ u (y i) (x-y i) := by
      simpa only [U, wardPartial_apply, smul_eq_mul, mul_comm] using
        ward_directional (fderiv ℝ u (y i)) (x-y i)
    rw [Pi.add_apply, Pi.add_apply, hsum, mul_one, rest, add_sub_cancel]
  have hsum : Continuous (fun x => ∑ a, U a x) := continuous_finsetSum _ fun a _ => hU a
  conv_lhs => rw [he]
  rw [mode_add hg h l i b (continuous_const.add hsum) (rest_continuous u (y i)),
    mode_add hg h l i b continuous_const hsum, mode_sum hg h l i b U hU]
  simp only [translation, affine, U, mode_const_mul]

theorem quadratic_integrable (hg : Fields G) (h : Apart k y)
    (l : Fin n → Fin 2) (i : Fin n) (b : Fin 3) :
    Integrable (fun x => |traction G l k y i b x| * ‖x-y i‖^2) := by
  refine ((hg.traction_from_support (fun _ hz => h.distinct i hz) l b).abs.mul
    ((continuous_id.sub continuous_const).norm.pow 2)).integrable_of_hasCompactSupport ?_
  exact ((traction_compact G l k y i b).comp_left (g := abs) abs_zero).mul_right

theorem mode_rest_bound (hg : Fields G) (h : Apart k y)
    (l : Fin n → Fin 2) (i : Fin n) (b : Fin 3) (u : RealTest) :
    |mode G l k y i b (rest u (y i))| ≤
      SchwartzMap.seminorm ℝ 0 2 u * quadratic G l i b k y := by
  rw [mode, abs_neg, quadratic, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (traction_integrable hg h l i b (rest_continuous _ _)).abs
      ((quadratic_integrable hg h l i b).const_mul _) ?_)
  intro x
  dsimp only
  rw [abs_mul, mul_left_comm (SchwartzMap.seminorm ℝ 0 2 u)]
  exact mul_le_mul_of_nonneg_left (rest_bound u (y i) x) (abs_nonneg _)

theorem mode_limit (ha : AffineLimit G K₀ Δ) (hq : QuadraticLimit G)
    (hg : Fields G) (l : Fin n → Fin 2) (i : Fin n) (b : Fin 3)
    (u : RealTest) :
    ShellLimit (fun k y => mode G l k y i b u) (componentAction Δ (K₀ n l) i b u) := by
  have h₁ := (ha.shift _ l i b).mul_left (u.continuous.comp (continuous_apply i))
  have h₂ := ShellLimit.sum fun a : Fin 3 => (ha.first _ l i a b).mul_left
    ((wardPartial ℝ a u).continuous.comp (continuous_apply i))
  have h₃ := (hq _ l i b).dominated_zero (H := fun k y => mode G l k y i b (rest u (y i)))
    (show 0 ≤ SchwartzMap.seminorm ℝ 0 2 u from apply_nonneg _ _)
    (fun _ _ h => mode_rest_bound hg h l i b u)
  refine ((h₁.add h₂).add h₃).congr (fun _ _ h => (mode_taylor hg h l i b u).symm) ?_
  intro y _
  simp [componentAction, mul_ite]

theorem boundary_limit (ha : AffineLimit G K₀ Δ) (hq : QuadraticLimit G)
    (hg : Fields G) : HasBoundaryLimit G K₀ Δ := by
  intro m l v _
  have hs := ShellLimit.sum fun i : Fin m =>
    ShellLimit.sum fun b : Fin 3 => mode_limit ha hq hg l i b (v b)
  have he : ShellLimit (charge G l v) (StressTensor.IsingIII.WardCharge.action Δ v (K₀ m l)) :=
    hs.congr (fun _ _ h => (charge_eq_sum hg h l v).symm)
      (fun y _ => sum_componentAction Δ (K₀ m l) v y)
  exact ⟨he.point, he.bound⟩

end Fields

end WardFlux.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
