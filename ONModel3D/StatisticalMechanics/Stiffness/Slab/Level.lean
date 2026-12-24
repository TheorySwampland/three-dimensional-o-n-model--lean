module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Prism
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Rate
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean

/-! The pressure per time step of a periodic prism in a homogeneous field. The field
is a bounded potential of the layers, so it changes the logarithm of the layer
norm by at most the total field of a layer, with and without a rotation. The
curvature in the field therefore bounds the pressure increase at zero field
from below, continuity/density-energy.md, equation (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open MeasureTheory PhaseDiagram LeeYang Filter
open FixedCenter.Large (prismMap uniform twist rate action)
open FixedCenter.Large.Charge
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β h t : ℝ} {M : ℕ} [NeZero M]


/-- The interaction inside a section together with the field. -/
def fieldPotential (β : ℝ) (i : Fin N) (h : ℝ) (M : ℕ) [NeZero M] : C(Plate M → Spin N, ℝ) :=
  sectionPotential N β M + ⟨fun s => h * ∑ x, (s x).val i, continuous_const.mul
    (continuous_finsetSum _ fun x _ => (EuclideanSpace.proj i).continuous.comp
      (continuous_subtypeVal.comp (continuous_apply x)))⟩

theorem act_prism (L : ℕ) [NeZero L] (σ : ZMod L × Plate M → Spin N) :
    act i Prod.fst (FixedCenter.Large.target (prismMap L M)) (fun _ => β) (fun _ => h) σ =
      ∑ k, (β * ∑ x, inner ℝ (σ (k, x)).val (σ (k+1, x)).val +
        fieldPotential β i h M fun x => σ (k, x)) := by
  have h1 := action_prism (N := N) β L M σ
  rw [show action (N := N) β (prismMap L M) = LayerBridge.Capacity.exchange Prod.fst
    (FixedCenter.Large.target (prismMap L M)) (fun _ => β) from
      FixedCenter.Large.Plane.action_eq β _] at h1
  rw [act, h1, projection, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ = _ + (sectionPotential N β M (fun x => σ (k, x)) + h * ∑ x, (σ (k, x)).val i)
  rw [Finset.mul_sum (f := fun x : Plate M => (σ (k, x)).val i)]
  ring

/-- The rotated prism in the field as a cycle of layers. -/
theorem integral_field_prism (hβ : 0 ≤ β) (hij : i ≠ j) (m : ℕ) (t : ℝ) :
    (∫ σ, Complex.exp (twist Prod.fst (FixedCenter.Large.target (prismMap (m+2) M)) (fun _ => β) i j
        (fun e => t * uniform e) σ) * (Real.exp (act i Prod.fst
          (FixedCenter.Large.target (prismMap (m+2) M)) (fun _ => β) (fun _ => h) σ) : ℂ)
      ∂prior (ZMod (m+2) × Plate M) N) =
      (cycle (prior (Plate M) N) (layerKernel β (fun _ => (plane hij).turn) (fun _ => t)
        (fieldPotential β i h M)) m : ℂ) := by
  let T := (plane hij).turn
  let K := layerKernel β (fun _ : Plate M => T) (fun _ => t) (fieldPotential β i h M)
  let F : (ZMod (m+2) → Plate M → Spin N) → ℂ := ring K (m+1)
  have he (σ : ZMod (m+2) × Plate M → Spin N) :
      Complex.exp (twist Prod.fst (FixedCenter.Large.target (prismMap (m+2) M)) (fun _ => β) i j
        (fun e => t * uniform e) σ) * (Real.exp (act i Prod.fst
          (FixedCenter.Large.target (prismMap (m+2) M)) (fun _ => β) (fun _ => h) σ) : ℂ) =
        F (Function.curry σ) := by
    have hr : F (Function.curry σ) = _ := ring_layer (β := β) (fun _ : Plate M => T) (fun _ => t)
      (fieldPotential β i h M) m (Function.curry σ)
    rw [hr, Complex.ofReal_exp, ← Complex.exp_add, uniform_eq_lateral, twist_prism hij, act_prism]
    congr 1
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_sub_distrib, mul_sub]
    change _ = β * ∑ x, T.link (t : ℂ) (σ (k, x)).val (σ (k+1, x)).val +
      ((fieldPotential β i h M fun x => σ (k, x) : ℝ) : ℂ)
    ring
  simp only [he]
  rw [FixedCenter.Large.Cylinder.integral_curry (C := ZMod (m+2)) (I := Plate M) F]
  exact integral_ring (layerKernel_hermitian hβ _ _) (layerKernel_positive hβ _ _) m

/-- The increase of the layer norm in the field against that at zero field. -/
theorem log_level_field_le (hβ : 0 ≤ β) (hij : i ≠ j) (hh : 0 ≤ h) (ht : t ≠ 0) :
    Real.log (FixedCenter.Large.Charge.level β (fun _ : Plate M => (plane hij).turn) (fun _ => t) (fieldPotential β i h M)) -
        Real.log (FixedCenter.Large.Charge.level β (fun _ : Plate M => (plane hij).turn) 0 (fieldPotential β i h M)) ≤
      t^2 / 2 * (M:ℝ)^2 * rate β i j M t + 2 * (h * (M:ℝ)^2) := by
  have hb (s : Plate M → Spin N) : |h * ∑ x, (s x).val i| ≤ h * (M:ℝ)^2 := by
    rw [abs_mul, abs_of_nonneg hh]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun x _ => ExternalField.Decay.abs_coord_le x i s).trans_eq ?_)) hh
    simp [sq]
  let T : Plate M → Turn N := fun _ => (plane hij).turn
  have h1 (u : Plate M → ℝ) : FixedCenter.Large.Charge.level β T u (fieldPotential β i h M) ≤
      Real.exp (h * (M:ℝ)^2) * FixedCenter.Large.Charge.level β T u (sectionPotential N β M) :=
by
    refine level_potential_le T u fun s => ?_
    change sectionPotential N β M s + h * ∑ x, (s x).val i ≤ sectionPotential N β M s + h * (M:ℝ)^2
    exact add_le_add le_rfl (abs_le.mp (hb s)).2
  have h2 (u : Plate M → ℝ) : FixedCenter.Large.Charge.level β T u (sectionPotential N β M) ≤
      Real.exp (h * (M:ℝ)^2) * FixedCenter.Large.Charge.level β T u (fieldPotential β i h M) := by
    refine level_potential_le T u fun s => ?_
    change sectionPotential N β M s ≤ sectionPotential N β M s + h * ∑ x, (s x).val i + h * (M:ℝ)^2
    linarith only [(abs_le.mp (hb s)).1]
  have hp (u : Plate M → ℝ) (V : C(Plate M → Spin N, ℝ)) : 0 < FixedCenter.Large.Charge.level β T u V := level_pos hβ T u V
  have h3 := Real.log_le_log (hp (fun _ => t) _) (h1 fun _ => t)
  have h4 := Real.log_le_log (hp 0 _) (h2 0)
  rw [Real.log_mul (Real.exp_pos _).ne' (hp _ _).ne', Real.log_exp] at h3 h4
  have h5 := log_sectionLevel (N := N) hβ hij M ht
  change Real.log (FixedCenter.Large.Charge.level β T (fun _ => t) (sectionPotential N β M)) =
    Real.log (FixedCenter.Large.Charge.level β T 0 (sectionPotential N β M)) + _ at h5
  linarith only [h3, h4, h5]

section Lower

variable {I E : Type} [Fintype I] [Fintype E] {u v : E → I} {J : E → ℝ} {w : I → ℝ}

theorem act_eq_energy : act (N := N) i u v J w =
    FixedCenter.Large.Plane.energy i u v J w (fun _ => 0) := by
  funext σ
  simp [act, FixedCenter.Large.Plane.energy]

/-- The curvature in a field along the plane bounds the relative weight from below. -/
theorem exp_curvature_le (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hw : ∀ x, 0 ≤ w x) (a : E → ℝ) :
    Real.exp (FixedCenter.Large.curvature u v J i j (act i u v J w) a / 2) ≤
      mean (act i u v J w) (fun σ => (Complex.exp (twist u v J i j a σ)).re) := by
  open FixedCenter.Large.Plane in
  let H := energy (N := N) i u v J w (fun _ => 0)
  have hH : Continuous H := continuous_energy continuous_const
  have hvis : Visible hij (fun _ : I → Spin N => (0:ℝ)) := fun _ _ => rfl
  have h1 : mean H (localRatio i j u v J w a) =
      mean H (fun σ => (Complex.exp (twist u v J i j a σ)).re) := by
    have h2 := integral_twist (u := u) (v := v) hij hJ hw hvis continuous_const a
      (F := fun _ => 1) continuous_const fun _ _ => rfl
    simp only [mul_one] at h2
    have h3 : ((∫ σ, localRatio i j u v J w a σ * Real.exp (H σ) ∂prior I N : ℝ) : ℂ) =
        ∫ σ, Complex.exp (twist u v J i j a σ) * (Real.exp (H σ) : ℂ) ∂prior I N := by
      rw [h2, ← integral_complex_ofReal]
      exact integral_congr_ae (ae_of_all _ fun σ => Complex.ofReal_mul _ _)
    have hc : Continuous fun σ : I → Spin N =>
        Complex.exp (twist u v J i j a σ) * (Real.exp (H σ) : ℂ) :=
      (continuous_twist a).cexp.mul (Complex.continuous_ofReal.comp hH.rexp)
    refine congrArg (· / partition H) ((congrArg Complex.re h3).trans ?_)
    refine (integral_re (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).symm.trans
      (integral_congr_ae (ae_of_all _ fun σ => ?_))
    exact Complex.re_mul_ofReal _ _
  have k1 : Continuous fun σ : I → Spin N =>
      bracket i j u v J w σ (fun x => FixedCenter.Large.cost u v J i j a (place hij σ x)) :=
    continuous_bracket (F := fun σ x => FixedCenter.Large.cost u v J i j a (place hij σ x))
      ((continuous_cost a).comp (continuous_place hij))
  have k2 : Continuous fun σ : I → Spin N =>
      bracket i j u v J w σ (fun x => (FixedCenter.Large.flow u v J i j a (place hij σ x))^2) :=
    continuous_bracket (F := fun σ x => (FixedCenter.Large.flow u v J i j a (place hij σ x))^2)
      (((continuous_flow a).comp (continuous_place hij)).pow 2)
  have hlc : localCurvature (N := N) i j u v J w a = fun σ =>
      bracket i j u v J w σ (fun x => FixedCenter.Large.cost u v J i j a (place hij σ x)) -
        bracket i j u v J w σ (fun x => (FixedCenter.Large.flow u v J i j a (place hij σ x))^2) :=
    funext fun σ => Twist.localCurvature_field hij a σ
  have hcc : Continuous (localCurvature (N := N) i j u v J w a) := hlc ▸ k1.sub k2
  have h4 : mean H (localCurvature i j u v J w a) =
      FixedCenter.Large.curvature u v J i j H a := by
    rw [hlc, LayerBridge.Capacity.mean_sub _ k1 k2 hH, FixedCenter.Large.curvature]
    exact congrArg₂ (· - ·) (mean_bracket hij hvis continuous_const (continuous_cost a))
      (mean_bracket hij hvis continuous_const ((continuous_flow a).pow 2))
  have h5 := (exp_mean_le hH (hcc.div_const 2)).trans (LayerBridge.Capacity.mean_mono hH
    (hcc.div_const 2).rexp (continuous_localRatio a) fun σ => exp_localCurvature_le hJ hw a σ)
  have h6 : mean H (fun σ => localCurvature i j u v J w a σ / 2) =
      FixedCenter.Large.curvature u v J i j H a / 2 := by
    rw [← h4, div_eq_inv_mul, ← LayerBridge.Capacity.mean_const_mul]
    exact congrArg (mean H) (funext fun σ => div_eq_inv_mul _ _)
  rw [h6, h1] at h5
  rw [act_eq_energy]
  exact h5

end Lower

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
