module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Relabel
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Order
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Torus
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Model
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The exchange action on a finite graph with a site field along one axis.
A reading which is positively correlated with the axial coordinates in every
nonnegative field has a mean which increases with the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open MeasureTheory PhaseDiagram LeeYang
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.OrderedPhase.Radial (Split Graph Density Positive proj_add_compl)
open scoped InnerProductSpace

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j k : Fin N} {A : Finset (Fin N)}
  {u v : E → I} {J : E → ℝ} {h h' : I → ℝ}


/-- The exchange energy together with a site field along the axis `i`. -/
def act (i : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ) (σ : I → Spin N) : ℝ :=
  exchange u v J σ + projection h i σ

theorem continuous_act (i : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ) :
    Continuous (act i u v J h) :=
  (LayerBridge.Capacity.continuous_exchange u v J N).add (continuous_projection h i)

/-- The two-block graph with equal couplings and a field in the first block. -/
def graph (u v : E → I) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) : Graph I E where
  x := u
  y := v
  J := J
  K := J
  h := h
  g := 0
  hJ := hJ
  hK := hJ
  hh := hh
  hg := le_rfl

theorem density_act (D : Split A i k) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) :
    Density D (graph u v hJ hh) (prior I N) (fun σ => Real.exp (act i u v J h σ)) 1 := by
  refine ⟨one_pos, fun H _ => ?_⟩
  rw [one_mul]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only
  rw [mul_comm]
  refine congrArg (_ * ·) ?_
  simp only [Graph.boltzmann, graph, act, exchange, projection,
    QuantumFieldTheory.SpinField.OrderedPhase.Radial.left,
    QuantumFieldTheory.SpinField.OrderedPhase.Radial.right,
    QuantumFieldTheory.SpinField.OrderedPhase.Radial.spin, Function.comp_apply, D.left, D.right,
    D.fst, Pi.zero_apply, zero_mul, add_zero, ← mul_add, proj_add_compl]

omit [Fintype E] in
theorem covariance_nonneg {H F G : (I → Spin N) → ℝ} (hH : Continuous H)
    (hp : Positive (prior I N) (fun σ => Real.exp (H σ)) F G) : 0 ≤ covariance H F G := by
  have hz : 0 < partition H := LeeYang.partition_pos hH
  have h1 (K : (I → Spin N) → ℝ) : (∫ σ, Real.exp (H σ) * K σ ∂prior I N) =
      mean H K * partition H := by
    rw [mean, div_mul_cancel₀ _ hz.ne']
    simp only [mul_comm]
  have h2 : (∫ σ, Real.exp (H σ) ∂prior I N) = partition H := rfl
  rw [Positive, h1 F, h1 G, h1 (fun σ => F σ * G σ), h2] at hp
  rw [covariance, sub_nonneg]
  have h3 : mean H F * mean H G * partition H^2 ≤ mean H (fun σ => F σ * G σ) * partition H^2 := by
    calc
      _ = mean H F * partition H * (mean H G * partition H) := by ring
      _ ≤ _ := hp
      _ = _ := by ring
  exact le_of_mul_le_mul_right h3 (pow_pos hz 2)

theorem covariance_sum {H F : (I → Spin N) → ℝ} (hH : Continuous H) (hF : Continuous F)
    (d : I → ℝ) (i : Fin N) : covariance H F (projection d i) =
      ∑ x, d x * covariance H F (fun σ => (σ x).val i) := by
  classical
  have hx (x : I) : Continuous fun σ : I → Spin N => (σ x).val i :=
    (EuclideanSpace.proj i).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))
  have hs (S : Finset I) (G : I → (I → Spin N) → ℝ) (hG : ∀ x, Continuous (G x)) :
      mean H (fun σ => ∑ x ∈ S, G x σ) = ∑ x ∈ S, mean H (G x) := by
    induction S using Finset.induction_on with
    | empty => simp [LayerBridge.Capacity.mean_const hH]
    | insert x S hxS ih =>
      simp only [Finset.sum_insert hxS]
      rw [LayerBridge.Capacity.mean_add H (hG x) (continuous_finsetSum _ fun y _ => hG y) hH, ih]
  have h1 : mean H (projection d i) = ∑ x, d x * mean H (fun σ => (σ x).val i) :=
    (hs Finset.univ (fun x σ => d x * (σ x).val i) fun x => (hx x).const_mul _).trans
      (Finset.sum_congr rfl fun x _ => LayerBridge.Capacity.mean_const_mul H _ _)
  have h2 : mean H (fun σ => F σ * projection d i σ) =
      ∑ x, d x * mean H (fun σ => F σ * (σ x).val i) := by
    have he (σ : I → Spin N) : F σ * projection d i σ = ∑ x, d x * (F σ * (σ x).val i) := by
      rw [projection, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    simp only [he]
    exact (hs Finset.univ (fun x σ => d x * (F σ * (σ x).val i)) fun x =>
      (hF.mul (hx x)).const_mul _).trans
        (Finset.sum_congr rfl fun x _ => LayerBridge.Capacity.mean_const_mul H _ _)
  rw [covariance, h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by rw [covariance]; ring

theorem act_add (d : I → ℝ) (s : ℝ) :
    act i u v J (fun x => h x + s * d x) = fun σ => act i u v J h σ + s * projection d i σ := by
  funext σ
  simp only [act, projection, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, add_assoc]

/-- Positive correlation with every axial coordinate makes the mean increase with the field. -/
theorem mean_mono {F : (I → Spin N) → ℝ} (hF : Continuous F)
    (hp : ∀ w : I → ℝ, (∀ x, 0 ≤ w x) → ∀ x,
      0 ≤ covariance (act i u v J w) F (fun σ => (σ x).val i))
    (hh : ∀ x, 0 ≤ h x) (hle : ∀ x, h x ≤ h' x) :
    mean (act i u v J h) F ≤ mean (act i u v J h') F := by
  let d (x : I) := h' x - h x
  let w (s : ℝ) (x : I) := h x + s * d x
  have hd (s : ℝ) : HasDerivAt (fun s => mean (act i u v J (w s)) F)
      (covariance (act i u v J (w s)) F (projection d i)) s := by
    simp only [w, act_add]
    exact mean_deriv (continuous_act i u v J h) hF (continuous_projection d i) s
  have hm : MonotoneOn (fun s => mean (act i u v J (w s)) F) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hd s).deriv, covariance_sum (continuous_act _ _ _ _ _) hF]
    refine Finset.sum_nonneg fun x _ => mul_nonneg (sub_nonneg.mpr (hle x)) (hp _ (fun y => ?_) x)
    exact add_nonneg (hh y) (mul_nonneg hs.1.le (sub_nonneg.mpr (hle y)))
  have he := hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have h0 : w 0 = h := by
    funext x
    simp [w]
  have h1 : w 1 = h' := by
    funext x
    simp [w, d]
  simpa only [h0, h1] using he

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
