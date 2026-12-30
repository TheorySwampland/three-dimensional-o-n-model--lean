module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Product
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A local inverse to left translation in the three-parameter chart.
Its absolute Jacobian varies smoothly on a fixed compact window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane.Change

open Filter Set
open Real (exp log)
open scoped Topology ContDiff

variable {g q : Parameter}

def offset (g q : Parameter) := (q.1-g.1)/exp g.2.1

def denominator (g q : Parameter) := 1 + g.2.2 * offset g q

def middle (g q : Parameter) := q.2.1 - g.2.1 - 2*log (denominator g q)

def pull (g q : Parameter) : Parameter :=
  (offset g q/denominator g q,middle g q,q.2.2 - exp (middle g q) * (g.2.2*denominator g q))

theorem pull_zero : pull 0 = id := by
  funext z
  simp [pull,middle,denominator,offset]

theorem pull_smooth (h : 0 < denominator g q) :
    ContDiffAt ℝ ∞ (Function.uncurry pull) (g,q) := by
  unfold Function.uncurry pull middle denominator offset
  fun_prop (disch := first | exact h.ne' | exact (Real.exp_pos _).ne')

theorem pull_factor (h : 0 < denominator g q) :
    factor g (pull g q) = (denominator g q)⁻¹ := by
  change 1-g.2.2*(offset g q/denominator g q) = _
  field_simp
  unfold denominator
  ring

theorem left (h : 0 < denominator g q) : product g (pull g q) = q := by
  rw [product,pull_factor h]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change g.1 + exp g.2.1 * (offset g q/denominator g q/(denominator g q)⁻¹) = _
    rw [div_inv_eq_mul,div_mul_cancel₀ _ h.ne',offset,mul_div_cancel₀ _ (Real.exp_pos _).ne']
    ring
  · change g.2.1 + -2 * log (denominator g q)⁻¹ + middle g q = q.2.1
    rw [middle,Real.log_inv]
    ring
  change exp (middle g q) * (g.2.2/(denominator g q)⁻¹) +
    (q.2.2 - exp (middle g q) * (g.2.2 * denominator g q)) = q.2.2
  rw [div_inv_eq_mul]
  ring

theorem right (h : 0 < factor g q) : pull g (product g q) = q := by
  have ho : offset g (product g q) = q.1/factor g q := by
    rw [offset,product]
    dsimp only
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  have hd : denominator g (product g q) = (factor g q)⁻¹ := by
    rw [denominator,ho]
    field_simp
    unfold factor
    ring
  have hm : middle g (product g q) = q.2.1 := by
    rw [middle,hd,Real.log_inv,product]
    dsimp only
    ring
  rw [pull,ho,hd,hm,div_inv_eq_mul,div_mul_cancel₀ _ h.ne']
  change (q.1,q.2.1,exp q.2.1 * (g.2.2/factor g q) + q.2.2 -
    exp q.2.1 * (g.2.2 * (factor g q)⁻¹)) = _
  rw [← div_eq_mul_inv,add_sub_cancel_left]

def jacobian (p : Parameter × Parameter) := (fderiv ℝ (pull p.1) p.2).det

theorem jacobian_zero : jacobian (0,0) = 1 := by
  change (fderiv ℝ (pull 0) 0).det = 1
  rw [pull_zero,fderiv_id]
  exact LinearMap.det_id

private theorem det_smooth (x : Parameter →L[ℝ] Parameter) :
    ContDiffAt ℝ ∞ (fun f : Parameter →L[ℝ] Parameter => f.det) x := by
  classical
  let b := Module.finBasis ℝ Parameter
  change ContDiffAt ℝ ∞ (fun f : Parameter →L[ℝ] Parameter => LinearMap.det f.toLinearMap) x
  simp_rw [← LinearMap.det_toMatrix b,Matrix.det_apply']
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  refine contDiffAt_prod fun i _ => ?_
  let L : (Parameter →L[ℝ] Parameter) →ₗ[ℝ] ℝ :=
    { toFun := fun f => LinearMap.toMatrix b b f.toLinearMap (σ i) i
      map_add' := fun f g => by simp
      map_smul' := fun c f => by simp }
  exact L.toContinuousLinearMap.contDiff.contDiffAt

theorem jacobian_smooth (h : 0 < denominator g q) :
    ContDiffAt ℝ ∞ jacobian (g,q) := by
  have hd : ContDiffAt ℝ ∞ (Function.uncurry fun p : Parameter × Parameter => pull p.1)
      ((g,q),q) :=
    (pull_smooth h).comp (f := fun p : (Parameter × Parameter) × Parameter => (p.1.1,p.2))
      ((g,q),q) (by fun_prop)
  have h₁ : ContDiffAt ℝ ∞ (fun p : Parameter × Parameter => fderiv ℝ (pull p.1) p.2)
      (g,q) := hd.fderiv (g := Prod.snd) contDiffAt_snd (by simp)
  exact (det_smooth _).comp (f := fun p : Parameter × Parameter => fderiv ℝ (pull p.1) p.2)
    (g,q) h₁

def weight (f : Parameter → ℝ) (p : Parameter × Parameter) := |jacobian p| * f (pull p.1 p.2)

theorem weight_smooth (h : 0 < denominator g q) (h' : 0 < jacobian (g,q))
    {f : Parameter → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiffAt ℝ ∞ (weight f) (g,q) :=
  ((jacobian_smooth h).abs h'.ne').mul (hf.contDiffAt.comp _ (pull_smooth h))

structure Regular (K : Set Parameter) : Prop where
  compact : IsCompact K
  around : K ∈ 𝓝 0
  safe : ∃ D : Set Parameter, IsOpen D ∧ 0 ∈ D ∧ ∀ g ∈ D, ∀ q ∈ K,
    0 < denominator g q ∧ 0 < jacobian (g,q)

theorem regular : ∃ K, Regular K := by
  have h : 0 < denominator 0 0 := by simp [denominator]
  have hh : ContinuousAt (Function.uncurry denominator) (0,0) := by
    unfold Function.uncurry denominator offset
    fun_prop (disch := exact (Real.exp_pos _).ne')
  have hp : 0 < jacobian (0,0) := jacobian_zero.symm ▸ one_pos
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    ((hh.eventually (lt_mem_nhds h)).and ((jacobian_smooth h).continuousAt.eventually (lt_mem_nhds hp)))
  refine ⟨Metric.closedBall 0 r,isCompact_closedBall _ _,Metric.closedBall_mem_nhds _ hr,
    Metric.ball 0 r,Metric.isOpen_ball,Metric.mem_ball_self hr,fun x hx y hy =>
      hb (show (x,y) ∈ Metric.closedBall (0,0) r from ?_)⟩
  rw [Metric.mem_closedBall,Prod.dist_eq,max_le_iff]
  exact ⟨(Metric.mem_ball.mp hx).le,hy⟩

theorem Regular.small {K : Set Parameter} (h : Regular K) :
    ∃ r > (0:ℝ), ∀ g ∈ Metric.ball (0:Parameter) r, ∀ q ∈ Metric.ball (0:Parameter) r,
      0 < factor g q ∧ product g q ∈ K := by
  have h₀ : 0 < factor 0 0 := by simp [factor]
  have hc : ContinuousAt (Function.uncurry factor) (0,0) := by
    unfold Function.uncurry factor
    fun_prop
  have hr := (product_smooth h₀).continuousAt
  have he := h.around
  rw [← zero_product 0] at he
  obtain ⟨r,hp,hb⟩ := Metric.eventually_nhds_iff.mp
    ((hc.eventually (lt_mem_nhds h₀)).and (hr.eventually (show ∀ᶠ z in 𝓝 (product 0 0), z ∈ K from he)))
  refine ⟨r,hp,fun g hg q hq => hb (show dist (g,q) (0,0) < r from ?_)⟩
  rw [Prod.dist_eq,max_lt_iff]
  exact ⟨hg,hq⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane.Change
end
