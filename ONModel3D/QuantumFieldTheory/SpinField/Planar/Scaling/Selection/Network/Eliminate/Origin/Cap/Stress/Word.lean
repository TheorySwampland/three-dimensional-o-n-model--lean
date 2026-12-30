module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Solve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Motion.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Motion.Response
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The exact tensor at separate points. A smooth stream which is constant
near every mark moves the marks: its gradient paired with the tensor is the
derivative of the spin correlation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Critical NonGaussian MeasureTheory Filter QFTInfra.CFT
open QFTInfra.Foundation
open Stress (magneticExtension strain)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window
open Stress.Visible.Spin (Family)
open Stress.Insertion.Radial (Space Primary magnify)
open Stress.Insertion.Radial.Mirror (evaluate evaluate_eq evaluate_smooth)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Selection.Letter.Packet.Field.Radial
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Reheat.Axis.Scalar (Entries)
open Thermal.Reheat.Axis.Scalar.Motion
open Collision.Split (bump)
open FirstZero.Ball (integrate Separate RealWord Analytic)
open Stress.Geometry (radius_smul)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential velocity velocity_trace)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {n : ℕ}

/-- The matrix elements of a tensor of energy three. -/
def table (Q : FieldLaw 2) (Δ : ℝ) (T : Family (space Q Δ)) : Entries := fun _ l y i j x =>
  evaluate (magneticExtension (normalizedKernel Q)) Δ l x y (T i j)

/-- The stream of a potential as a plain vector field. -/
def current (P : Potential) : Velocity := fun i => ⇑(velocity P i)

theorem table_regular (s : System Q Δ) {T : Family (space Q Δ)}
    (hT : T ∈ tensors (magneticExtension (normalizedKernel Q)) Δ) : Regular (table Q Δ T) := by
  intro n l y x hd i j
  have h := (evaluate_smooth s.geometry.conformal s.geometry.bounded (hT.2 i j).1 l
    (p := (x,y)) hd).continuousAt
  exact h.comp (f := fun p : Config 2 n × Point 2 => (p.2,p.1)) (x := (y,x)) continuous_swap.continuousAt

theorem current_solenoidal {P : Potential} (h : ∀ i j, HasCompactSupport ⇑(P i j)) :
    Solenoidal (current P) := by
  refine ⟨fun j => (velocity P j).smooth _,
    Selection.Observation.Estimate.Discrete.Common.Stokes.velocity_compact h,fun x => ?_⟩
  have h₁ := velocity_trace P x
  rw [Stress.trace_strain] at h₁
  exact h₁

private theorem slot_derived (f : Fin n → RealTest) (u : Config 2 n) (k i : Fin n) (x : Point 2) :
    derived f u k i x = slot f u k i x := by
  by_cases hi : i = k
  · subst hi
    rw [slot_self,derived,Function.update_self,sum_apply]
    have hu : u i = ∑ d, u i d • (Pi.single d (1:ℝ) : Point 2) := by
      funext e
      simp [Finset.sum_apply,Pi.single_apply]
    conv_rhs => rw [hu,map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_smul]
    rfl
  rw [slot_of_ne f u hi,derived,Function.update_of_ne hi]

private theorem value_eq (hm : RepresentsCompactMoments (normalizedLaw Q) (normalizedKernel Q))
    (l : Fin n → Fin 2) {f : Fin n → RealTest} (hf : ∀ k, HasCompactSupport ⇑(f k)) (u : Config 2 n) :
    (∑ k, ∫ ω, product₀ l (derived f u k) ω ∂(normalizedLaw Q).toMeasure) =
      ∫ z, normalizedKernel Q n l z * fderiv ℝ (fun w : Config 2 n => ∏ k, f k (w k)) z u := by
  have hs (k : Fin n) := hm n l (slot f u k) (slot_compact hf u k)
  simp_rw [fderiv_product f u,Finset.mul_sum]
  rw [integral_finsetSum _ fun k _ => (hs k).1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← (hs k).2]
  have he : derived f u k = slot f u k := funext fun i => SchwartzMap.ext (slot_derived f u k i)
  rw [he]
  rfl

private theorem mixed_eq (s : System Q Δ) {T : Family (space Q Δ)}
    (hT : T ∈ tensors (magneticExtension (normalizedKernel Q)) Δ) (l : Fin n → Fin 2)
    {f : Fin n → RealTest} {P : Potential} {r : Spacing} (h : Clear (Block.mk n l f) P r) (x : Point 2) :
    mixed (table Q Δ T) l (current P) f x =
      ∑ i, ∑ j, strain (velocity P) x i j * reading Q Δ (Block.mk n l f) r (T i j) x := by
  let G := magneticExtension (normalizedKernel Q)
  let a : Block := ⟨n,l,f⟩
  have hd (y : Config 2 n) : Thermal.Reheat.Axis.Scalar.Motion.density (table Q Δ T) l (current P) y x =
      ∑ i, ∑ j, strain (velocity P) x i j * table Q Δ T n l y i j x := by
    have h₁ (i j : Fin 3) : table Q Δ T n l y i j x = table Q Δ T n l y j i x := by
      unfold table
      rw [hT.1.symmetric i j]
    have h₂ (i j : Fin 3) : strain (velocity P) x i j =
      (fderiv ℝ (current P j) x (Pi.single i 1) + fderiv ℝ (current P i) x (Pi.single j 1)) / 2 := rfl
    have h₃ (i : Fin 3) : Rotation.axis i = Pi.single i 1 := rfl
    simp only [Thermal.Reheat.Axis.Scalar.Motion.density,h₂,h₃,Fin.sum_univ_three,h₁ 1 0,h₁ 2 0,h₁ 2 1]
    ring
  change (∫ y : Config 2 n, Thermal.Reheat.Axis.Scalar.Motion.density (table Q Δ T) l (current P) y x * ∏ i, f i (y i)) = _
  by_cases hx : ∃ i j, strain (velocity P) x i j ≠ 0
  · obtain ⟨i,j,hx⟩ := hx
    have har := h.around x i j hx
    let V : space Q Δ := ∑ i, ∑ j, strain (velocity P) x i j • T i j
    have h₄ : (∑ i, ∑ j, strain (velocity P) x i j * reading Q Δ a r (T i j) x) = reading Q Δ a r V x := by
      have h₅ (v : space Q Δ) : reading Q Δ a r v x = (r.val^3)⁻¹ * ⟪v,outer Q Δ a x r⟫ := reading_eq s har v
      simp only [h₅,V,sum_inner,real_inner_smul_left,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    rw [h₄]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    by_cases hy : ∏ i, f i (y i) = 0
    · change _ = (∏ i, f i (y i)) * _
      rw [hy,mul_zero,zero_mul]
    have hm (i : Fin n) : y i ∈ tsupport ⇑(f i) :=
      subset_tsupport _ (Finset.prod_ne_zero_iff.mp hy i (Finset.mem_univ i))
    have hfar (i : Fin n) : r.val < radius (y i - x) := har.far i _ (hm i)
    have hinj : Function.Injective (Fin.cons x y) := by
      refine Fin.cons_injective_iff.mpr ⟨?_,fun i j hij => ?_⟩
      · rintro ⟨i,hi⟩
        have h₅ := hfar i
        have h₆ : radius (y i - x) = 0 := by rw [hi,sub_self]; simp [radius]
        exact (h₆ ▸ h₅).not_ge r.property.le
      by_contra hne
      exact Set.disjoint_left.mp (har.separate hne) (hm i) (hij.symm ▸ hm j)
    have hq : ∀ i, 1 < radius (magnify r.val⁻¹ (x,y) i) := fun i => by
      change 1 < radius (r.val⁻¹ • (y i - x))
      rw [radius_smul (inv_pos.mpr r.property).le,← div_eq_inv_mul]
      exact (one_lt_div r.property).mpr (hfar i)
    have h₆ (i j : Fin 3) : table Q Δ T n l y i j x =
        Stress.Multiple.Expansion.measure G Δ l r.val⁻¹ x y (T i j) :=
      evaluate_eq s.geometry.conformal s.geometry.bounded (hT.2 i j).1 l hinj (inv_pos.mpr r.property) hq
    change Thermal.Reheat.Axis.Scalar.Motion.density (table Q Δ T) l (current P) y x * _ = (∏ i, f i (y i)) *
      Stress.Multiple.Expansion.measure G Δ l r.val⁻¹ x y V
    rw [hd,mul_comm]
    refine congrArg (_ * ·) ?_
    simp only [V,map_sum,map_smul,smul_eq_mul,h₆]
  push Not at hx
  simp only [hd,hx,zero_mul,Finset.sum_const_zero,integral_zero]

/-- The word law at separate points. -/
theorem point_law (s : System Q Δ) (ha : Analytic (normalizedKernel Q)) {T : Family (space Q Δ)}
    (hT : T ∈ tensors (magneticExtension (normalizedKernel Q)) Δ) (h : Solves Q Δ T)
    (l : Fin n → Fin 2) {P : Potential} (hP : ∀ i j, HasCompactSupport ⇑(P i j)) {y u : Config 2 n}
    (hy : y ∈ zone (current P) u) :
    force (table Q Δ T) l (current P) y = fderiv ℝ (normalizedKernel Q n l) y u := by
  have hv := current_solenoidal hP
  have hk : ContDiffOn ℝ 1 (normalizedKernel Q n l) {z | Function.Injective z} :=
    fun z hz => (ha n l z hz).contDiffAt.contDiffWithinAt
  refine tendsto_nhds_unique_of_eventuallyEq (force_bump_limit (table_regular s hT) l hv hy)
    (bump_derivative_limit hy.1 hk u) ((eventually_bumps hy).mono fun m hm => ?_)
  let f : Fin n → RealTest := fun k => bump (y k) m
  have hf : Steady f u P := ⟨hm.2.1,hm.1,hP,fun k x hx =>
    (eventually_all.mpr fun i => hm.2.2 k i x hx).mono fun z hz => funext hz⟩
  obtain ⟨r,D,hr⟩ := hf.room
  let b : Spacing := ⟨min r 1,lt_min hr.radius one_pos⟩
  let t : Trial := ⟨n,l,f,u,P,b,hf,min_le_right _ _,clear_of_room hf hr l (min_le_left _ _)⟩
  have h₁ := h t
  have h₂ : t.pair Q Δ T = ∫ x, mixed (table Q Δ T) l (current P) f x :=
    integral_congr_ae (.of_forall fun x => (mixed_eq s hT l t.clear x).symm)
  have h₃ : t.value (normalizedLaw Q) = -∫ z, normalizedKernel Q n l z *
      fderiv ℝ (fun w : Config 2 n => ∏ k, f k (w k)) z u := congrArg Neg.neg (value_eq s.moments l hm.2.1 u)
  exact (interchange (table_regular s hT) l hv hm.1 hm.2.1 hm.2.2).trans (h₂.symm.trans (h₁.trans h₃))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
