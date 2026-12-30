module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The part of energy at most three of a local tensor of spin two. It has
energy exactly three and is primary. The rest is small on a large sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Critical hiding rotate
open MeasureTheory NonGaussian QFTInfra.CFT Filter
open Critical.Interaction (Reconstructs Scales OrthogonalLaw)
open QFTInfra.Field.CorrelationFunction
open Equator.Rigid (normalizedKernel normalizedLaw)
open Equator.Rigid.Special
open Equator.Rigid.Special.Parity (rotate rotate_neg)
open Selection.Letter.Packet.Field.Radial
open Selection.Letter.Packet.Field.Annulus.Symmetry (pull)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress (magneticExtension Tensor)
open Stress.Visible.Spin (Family)
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (Internal GapAbove)
open Thermal.Infrared.Energy (cut cut_mem cut_norm cut_perp commute_projection)
open scoped RealInnerProductSpace

section
variable {G : ScalarStressKernel 2 (Fin 2)} {Δ q t p δ : ℝ}

/-- A symmetric traceless family which rotates as a tensor and is even
under the internal reflections. -/
structure SpinTwo (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (v : Family (Space G Δ)) : Prop where
  symmetric : ∀ i j, v i j = v j i
  trace : ∑ i, v i i = 0
  turn : ∀ B : Tensor, B.transpose * B = 1 → ∀ i j, spatial G Δ B (v i j) = rotate B v i j
  internal : ∀ i j, Internal (v i j)

/-- The tensors of energy three. -/
def tensors (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) : Submodule ℝ (Family (Space G Δ)) where
  carrier := {v | SpinTwo G Δ v ∧ ∀ i j, v i j ∈ Primary G Δ 3}
  zero_mem' := by
    refine ⟨⟨fun _ _ => rfl,by simp,fun B _ i j => ?_,fun i j a _ => ?_⟩,fun i j => Submodule.zero_mem _⟩
    · simp [rotate]
    simp
  add_mem' := by
    rintro v w ⟨hv,hv'⟩ ⟨hw,hw'⟩
    refine ⟨⟨fun i j => congrArg₂ (· + ·) (hv.symmetric i j) (hw.symmetric i j),?_,fun B hB i j => ?_,
      fun i j a ha => ?_⟩,fun i j => Submodule.add_mem _ (hv' i j) (hw' i j)⟩
    · simp only [Pi.add_apply,Finset.sum_add_distrib,hv.trace,hw.trace,add_zero]
    · change spatial G Δ B (v i j + w i j) = _
      rw [map_add,hv.turn B hB,hw.turn B hB]
      simp only [rotate,Pi.add_apply,smul_add,Finset.sum_add_distrib]
    change ⟪v i j + w i j,_⟫ = 0
    rw [inner_add_left,hv.internal i j a ha,hw.internal i j a ha,add_zero]
  smul_mem' := by
    rintro c v ⟨hv,hv'⟩
    refine ⟨⟨fun i j => congrArg (c • ·) (hv.symmetric i j),?_,fun B hB i j => ?_,fun i j a ha => ?_⟩,
      fun i j => Submodule.smul_mem _ c (hv' i j)⟩
    · simp only [Pi.smul_apply,← Finset.smul_sum,hv.trace,smul_zero]
    · change spatial G Δ B (c • v i j) = _
      rw [map_smul,hv.turn B hB]
      simp only [rotate,Pi.smul_apply,Finset.smul_sum,smul_comm c]
    change ⟪c • v i j,_⟫ = 0
    rw [real_inner_smul_left,hv.internal i j a ha,mul_zero]

variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)

theorem tensors_finite (hf : FiniteDimensional ℝ (Band G Δ 3)) : FiniteDimensional ℝ (tensors G Δ) := by
  let L : tensors G Δ →ₗ[ℝ] (Fin 3 → Fin 3 → Band G Δ 3) :=
    { toFun := fun v i j => ⟨v.val i j,(v.property.2 i j).1.band⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective L fun v w h => Subtype.ext (funext fun i => funext fun j => ?_)
  exact congrArg Subtype.val (congrFun (congrFun h i) j)

theorem cut_flow (ht : UnitRadius t) (x : Space G Δ) :
    cut hc hb p (flow G Δ t x) = flow G Δ t (cut hc hb p x) := by
  let _ : CompleteSpace ↥(Band G Δ p) := (Thermal.Infrared.Spin.closed_band hc hb p).completeSpace_coe
  unfold cut
  exact commute_projection _ _ (flow_symm hc hb ht) (band_invariant hc hb ht p)
    (band_invariant hc hb ht p) x

theorem flow_tail (hδ : 0 < δ) (hgap : GapAbove G Δ δ) (ht : UnitRadius t) (x : Space G Δ) :
    ‖flow G Δ t x - cut hc hb 3 (flow G Δ t x)‖ ≤ t^(3+δ) * (2 * ‖x‖) := by
  rw [cut_flow hc hb ht,← map_sub]
  have hx := Submodule.orthogonal_le (hgap (3+δ) le_rfl) (cut_perp hc hb 3 x)
  refine (Stress.Multiple.Expansion.orthogonal_decay hc hb (by positivity) ht hx).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht.1.le _))
  rw [two_mul]
  exact (norm_sub_le ..).trans (add_le_add le_rfl (cut_norm hc hb 3 x))

theorem low_mem (hf : FiniteDimensional ℝ (Band G Δ 3)) (hg : Stress.Insertion.Radial.Mirror.Gain (spin G) Δ q) (hq : 2 < q)
    {v : Family (Space G Δ)} (h : SpinTwo G Δ v) : (fun i j => cut hc hb 3 (v i j)) ∈ tensors G Δ := by
  let y : Family (Space G Δ) := fun i j => cut hc hb 3 (v i j)
  have hm (i j) : y i j ∈ Band G Δ 3 := cut_mem hc hb _ _
  have hl (i j) : Lowest (y i j) := by
    refine hg.lowest hc hb (hm i j) (by linarith) (Parity.cut_internal hc hb 3 (h.internal i j)) ?_
    exact Parity.cut_even hc hb 3 ((h.turn (-1) (by simp) i j).trans (rotate_neg v i j))
  have hsym (i j) : y i j = y j i := congrArg (cut hc hb 3) (h.symmetric i j)
  have htr : ∑ i, y i i = 0 := by
    unfold y
    rw [← map_sum,h.trace,map_zero]
  have ho (B : Tensor) (hB : B.transpose * B = 1) (i j : Fin 3) :
      spatial G Δ B (y i j) = rotate B y i j := Parity.rotate_cut hc hb v hB (h.turn B hB) i j
  exact ⟨⟨hsym,htr,ho,fun i j => Parity.cut_internal hc hb 3 (h.internal i j)⟩,
    Parity.threshold hc hb hf y hsym htr ho hm hl⟩

end

variable {Q : FieldLaw 2} {Δ : ℝ} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    (s : System Q Δ) (hw : Reconstructs (normalizedLaw Q) M W) (ho : OrthogonalLaw (normalizedLaw Q))

/-- The symmetries of the local tensor pass to its radial vector. -/
theorem read_spinTwo {r : Spacing} {X : Family (Ambient Q)} (hl : ∀ i j, X i j ∈ interior Q 0 r)
    (hs : ∀ i j, X i j = X j i) (ht : ∑ i, X i i = 0)
    (hm : ∀ O : Tensor, ∀ hO : O.transpose * O = 1, ∀ i j,
      Interior.turn s hw hO (X i j) = rotate O X i j)
    (hi : ∀ d : Fin 2, ∀ i j, pull s ho (Interior.color d) (X i j) = X i j) :
    SpinTwo (magneticExtension (normalizedKernel Q)) Δ fun i j => Interior.read s r (X i j) := by
  have he (i j) : Interior.read s r (X i j) = inward s 0 r ⟨X i j,hl i j⟩ :=
    Interior.read_ball s r ⟨X i j,hl i j⟩
  refine ⟨fun i j => congrArg (Interior.read s r) (hs i j),?_,fun O hO i j => ?_,fun i j => ?_⟩
  · rw [← map_sum,ht,map_zero]
  · rw [he,← Interior.read_turn s hw hO]
    change Interior.read s r (Interior.turn s hw hO (X i j)) = _
    rw [hm O hO]
    simp only [rotate,map_sum,map_smul]
  rw [he]
  exact Interior.internal s ho ⟨X i j,hl i j⟩ fun d => hi d i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
