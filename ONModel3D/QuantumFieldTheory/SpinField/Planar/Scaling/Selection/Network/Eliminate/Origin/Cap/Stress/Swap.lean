module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Rule
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! The exchange of the two spin components acts on the exact tensor. The
mean of the tensor and of its image is neutral under all internal rotations
that keep the axes, and it satisfies the same word law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Critical NonGaussian MeasureTheory Filter QFTInfra.CFT
open QFTInfra.Foundation
open Critical.Interaction (OrthogonalLaw)
open Stress (magneticExtension)
open Stress.Visible.Spin (Family)
open Stress.Insertion.Radial (Space Primary Eigen Good state vector flow UnitRadius spatial spatial_state
  vector_eq_state magnify external magnify_injective clm_ext_vector)
open Stress.Insertion.Radial.Mirror (evaluate evaluate_formula Internal Balanced Neutral)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Selection.Letter.Packet.Field.Radial
open Selection.Letter.Packet.Field.Annulus.Symmetry (action action_state action_flow factor kernel_sign)
open Recovery.Letter.Restart.Symmetry (Group3 Signed)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut)
open Thermal.Reheat.Axis.Scalar (Entries)
open Thermal.Reheat.Axis.Scalar.Motion
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential velocity)
open scoped Topology RealInnerProductSpace ContDiff

variable {Q : FieldLaw 2} {Δ : ℝ} {n : ℕ}

/-- The word law of a radial tensor at separate points. -/
def Pointed (Q : FieldLaw 2) (Δ : ℝ) (T : Family (space Q Δ)) : Prop :=
  ∀ {n : ℕ} (l : Fin n → Fin 2) {P : Potential}, (∀ i j, HasCompactSupport ⇑(P i j)) →
    ∀ {y u : Config 2 n}, y ∈ zone (current P) u →
      force (table Q Δ T) l (current P) y = fderiv ℝ (normalizedKernel Q n l) y u

/-- The exchange of the two spin components. -/
def exchange : Group3 := (1,⟨Equiv.swap 0 1,fun _ => false⟩)

theorem exchange_square : exchange * exchange = 1 := by
  refine Prod.ext (mul_one _) ?_
  change (⟨_,_⟩ : Signed (Fin 2)) = ⟨_,_⟩
  congr 1
  exact Equiv.swap_mul_self _ _

theorem factor_exchange (l : Fin n → Fin 2) : factor exchange.2 l = 1 :=
  Finset.prod_eq_one fun _ _ => rfl

variable (s : System Q Δ) (ho : OrthogonalLaw (normalizedLaw Q))

theorem exchange_state (l : Fin n → Fin 2) {x : Config 2 n} (hx : Good x) :
    action s ho exchange (state (magneticExtension (normalizedKernel Q)) Δ l x) =
      state (magneticExtension (normalizedKernel Q)) Δ (Equiv.swap 0 1 ∘ l) x := by
  rw [action_state s ho exchange l hx,factor_exchange,one_smul]
  congr 1
  funext i
  exact (Recovery.Letter.Restart.Symmetry.matrix_point (1 : Signed (Fin 3)) (x i)).trans rfl

theorem exchange_twice (v : space Q Δ) : action s ho exchange (action s ho exchange v) = v := by
  have h := congrArg (fun g => action s ho g v) exchange_square
  simp only [map_mul,map_one] at h
  exact h

theorem exchange_inner (v w : space Q Δ) :
    ⟪action s ho exchange v,w⟫ = ⟪v,action s ho exchange w⟫ := by
  rw [← (action s ho exchange).inner_map_map v,exchange_twice]

theorem exchange_eigen {v : space Q Δ} (h : Eigen (magneticExtension (normalizedKernel Q)) Δ 3 v) :
    Eigen (magneticExtension (normalizedKernel Q)) Δ 3 (action s ho exchange v) := by
  intro t ht
  rw [← action_flow s ho ht,h t ht,map_smul]

theorem balanced_swap {l : Fin n → Fin 2} (h : Balanced (Equiv.swap 0 1 ∘ l)) : Balanced l := by
  intro j
  refine (Finset.prod_congr rfl fun k _ => ?_).trans (h (Equiv.swap 0 1 j))
  simp only [Function.comp_apply,(Equiv.swap (0 : Fin 2) 1).injective.eq_iff]

theorem exchange_spinTwo {T : Family (space Q Δ)} (h : SpinTwo (magneticExtension (normalizedKernel Q)) Δ T) :
    SpinTwo (magneticExtension (normalizedKernel Q)) Δ fun i j => action s ho exchange (T i j) := by
  let G := magneticExtension (normalizedKernel Q)
  let U := action s ho exchange
  have hc := s.geometry.conformal
  refine ⟨fun i j => congrArg U (h.symmetric i j),?_,fun B hB i j => ?_,fun i j a ha => ?_⟩
  · rw [← map_sum,h.trace,map_zero]
  · have he : (spatial G Δ B).comp U.toContinuousLinearEquiv.toContinuousLinearMap =
        U.toContinuousLinearEquiv.toContinuousLinearMap.comp (spatial G Δ B) := by
      apply clm_ext_vector
      intro a
      change spatial G Δ B (U (vector G Δ a)) = U (spatial G Δ B (vector G Δ a))
      rw [vector_eq_state,exchange_state s ho _ a.good,spatial_state hc hB _ a.good,
        spatial_state hc hB _ a.good,exchange_state s ho _ (a.good.spatial hB)]
    refine (DFunLike.congr_fun he (T i j)).trans ?_
    change U (spatial G Δ B (T i j)) = _
    rw [h.turn B hB]
    simp only [Equator.Rigid.Special.Parity.rotate,map_sum,map_smul]
    rfl
  change ⟪U (T i j),vector G Δ a⟫ = 0
  rw [exchange_inner,vector_eq_state,exchange_state s ho _ a.good]
  exact (h.internal i j).state (fun hb => ha (balanced_swap hb)) a.good

theorem exchange_evaluate {v : space Q Δ} (hv : Eigen (magneticExtension (normalizedKernel Q)) Δ 3 v)
    (l : Fin n → Fin 2) (x : Point 2) (y : Config 2 n) :
    evaluate (magneticExtension (normalizedKernel Q)) Δ l x y (action s ho exchange v) =
      evaluate (magneticExtension (normalizedKernel Q)) Δ (Equiv.swap 0 1 ∘ l) x y v := by
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  by_cases hd : Function.Injective (Fin.cons x y)
  · obtain ⟨r,hr,he⟩ := Stress.Insertion.Radial.Mirror.has_scale hd
    have hz : Good (inversion ∘ magnify r (x,y)) :=
      (external l (magnify_injective (p := (x,y)) hr (Fin.cons_injective_iff.mp hd).2) he).good
    rw [evaluate_formula hc hb (exchange_eigen s ho hv) l (p := (x,y)) hd hr he,
      evaluate_formula hc hb hv _ (p := (x,y)) hd hr he,exchange_inner,exchange_state s ho l hz]
  simp only [evaluate,hd,dite_false,zero_apply]

theorem Pointed.swap {T : Family (space Q Δ)} (hT : T ∈ tensors (magneticExtension (normalizedKernel Q)) Δ)
    (h : Pointed Q Δ T) : Pointed Q Δ fun i j => action s ho exchange (T i j) := by
  intro n l P hP y u hy
  have h₁ : force (table Q Δ fun i j => action s ho exchange (T i j)) l (current P) y =
      force (table Q Δ T) (Equiv.swap 0 1 ∘ l) (current P) y := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg (· * _) ?_
    exact exchange_evaluate s ho (hT.2 i j).1 l x y
  rw [h₁,h _ hP hy]
  refine congrArg (fun L : Config 2 n →L[ℝ] ℝ => L u) (Filter.EventuallyEq.fderiv_eq ?_)
  filter_upwards [(Stress.Fixed.Construction.isOpen_injective_config n).eventually_mem hy.1] with z hz
  rw [kernel_sign s ho exchange.2 l hz,factor_exchange,one_mul]
  rfl

private theorem density_integrable {F : Entries} (h : Regular F) (l : Fin n → Fin 2) {v : Velocity}
    (hv : Solenoidal v) {y u : Config 2 n} (hy : y ∈ zone v u) :
    Integrable (Thermal.Reheat.Axis.Scalar.Motion.density F l v y) := by
  have hc : Continuous (Thermal.Reheat.Axis.Scalar.Motion.density F l v y) :=
    continuous_iff_continuousAt.mpr fun x =>
      (continuous_density h l hv hy x).comp (f := fun x => (y,x)) (Continuous.prodMk_right y).continuousAt
  refine hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (isCompact_iUnion fun i => hv.compact i) fun x hx => ?_)
  by_contra hn
  refine hx (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_)
  have hvj : x ∉ tsupport (v j) := fun hj => hn (Set.mem_iUnion.mpr ⟨j,hj⟩)
  rw [fderiv_of_notMem_tsupport ℝ hvj,zero_apply,mul_zero]

include s in
theorem Pointed.mean {T U : Family (space Q Δ)} (hT : T ∈ tensors (magneticExtension (normalizedKernel Q)) Δ)
    (hU : U ∈ tensors (magneticExtension (normalizedKernel Q)) Δ) (h : Pointed Q Δ T) (h' : Pointed Q Δ U) :
    Pointed Q Δ ((1/2 : ℝ) • (T + U)) := by
  intro n l P hP y u hy
  have hv := current_solenoidal hP
  have hs : force (table Q Δ ((1/2 : ℝ) • (T + U))) l (current P) y =
      1/2 * (force (table Q Δ T) l (current P) y + force (table Q Δ U) l (current P) y) := by
    unfold force
    rw [← integral_add (density_integrable (table_regular s hT) l hv hy)
      (density_integrable (table_regular s hU) l hv hy),← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Thermal.Reheat.Axis.Scalar.Motion.density,table,Pi.smul_apply,Pi.add_apply,map_smul,map_add,
      smul_eq_mul,← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hs,h l hP hy,h' l hP hy]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
