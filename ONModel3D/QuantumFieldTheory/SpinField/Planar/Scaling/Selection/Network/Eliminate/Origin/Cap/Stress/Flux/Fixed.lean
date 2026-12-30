module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Identity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The action of a conformal field on a magnetic mark. Its value at
the mark contributes the translation and its linear part the weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Equator.Rigid (normalizedKernel)
open Planar.Stress (Tensor magneticExtension)
open Planar.Stress.Insertion.Radial (Space Primary Eigen Good Word vector vector_eq_state)
open Planar.Stress.Insertion.Radial.Mirror (evaluate evaluate_smooth active values active_entry)
open Planar.Stress.WardFlux (jac)
open Planar.Stress.WardFlux.Single (Killing)
open Planar.Stress.Visible.Spin (Family)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology ContDiff RealInnerProductSpace

open Planar.Stress.Fixed (Observable)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ R₀ : ℝ} {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table} {κ M δ K : ℝ} {m : Mesh ν F p Q R₀} {X : ℕ → Observable} {U : Ultrafilter ℕ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

variable {χ : Point 2 → ℝ} {x : Point 2} {z : Config 2 n} {V : Point 2 → Point 2}

theorem killing_sub_const (hV : ContDiff ℝ ∞ V) (hk : Killing V) (v : Point 2) :
    Killing (fun y => V y - v) := by
  have he : (fun y => V y - v) = V + fun _ => -v := funext fun _ => sub_eq_add_neg _ _
  rw [he]
  exact hk.add (Killing.constant _) hV contDiff_const

theorem Screen.relative (h : Screen R₀ x z χ) (S : Scene hν s T W κ M δ m X U K Λ)
    (η : Fin n → Mark) (l : Fin 2) (hV : ContDiff ℝ ∞ V) (hk : Killing V) :
    charge (tensorAt Λ Δ W (Fin.cons (.inl l) η) (Fin.cons x z)) (fun y => V y - V x) χ =
      primaryRate Δ V x * lone Λ Δ W η z (.inl l) x := by
  obtain ⟨R,hr⟩ := clearing h.free
  obtain ⟨C,_,hc⟩ := S.anchor_bound hr hV hk
  have ht : Tendsto (fun d : ℝ => C*d^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Continuous fun d : ℝ => C*d^2 from by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  symm
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hr.pos),Ioo_mem_nhdsGT zero_lt_one] with d hd hd'
  have hd₁ : 2*d < R := by linarith only [hd.2]
  have hs := shrink_screen hr hd.1 hd₁ base_reach
  rw [frameMap_base] at hs
  have hh := hc hd.1 hd₁ hd'.2.le η l
  rw [effect_anchor S hr hd.1 hd₁ hd'.2.le η (.inl l) hV,
    hs.compare h S η (.inl l) (hV.sub contDiff_const) (killing_sub_const hV hk (V x)),
    mul_assoc d,← mul_sub,abs_mul,abs_of_pos hd.1] at hh
  exact (mul_le_mul_iff_right₀ hd.1).mp (hh.trans_eq (by ring))

theorem Screen.constant (h : Screen R₀ x z χ) (S : Scene hν s T W κ M δ m X U K Λ)
    (η : Fin n → Mark) (μ : Mark) (v : Point 2) :
    charge (tensorAt Λ Δ W (Fin.cons μ η) (Fin.cons x z)) (fun _ => v) χ =
      ∑ j, v j * charge (tensorAt Λ Δ W (Fin.cons μ η) (Fin.cons x z)) (fun _ => axis j) χ := by
  let H := tensorAt Λ Δ W (Fin.cons μ η) (Fin.cons x z)
  have hi (j : Fin 3) : Integrable (fun y => v j * density H (fun _ => axis j) χ y) :=
    (h.integrable S η μ continuous_const).const_mul _
  unfold charge
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ => hi j]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [density,Finset.mul_sum,axis,Pi.single_apply,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem Screen.field (h : Screen R₀ x z χ) (S : Scene hν s T W κ M δ m X U K Λ)
    (η : Fin n → Mark) (l : Fin 2) (hV : ContDiff ℝ ∞ V) (hk : Killing V) :
    charge (tensorAt Λ Δ W (Fin.cons (.inl l) η) (Fin.cons x z)) V χ =
      (∑ j, V x j * charge (tensorAt Λ Δ W (Fin.cons (.inl l) η) (Fin.cons x z)) (fun _ => axis j) χ) +
        primaryRate Δ V x * lone Λ Δ W η z (.inl l) x := by
  rw [← h.relative S η l hV hk,← h.constant S η (.inl l) (V x)]
  unfold charge
  rw [← integral_add (h.integrable S η (.inl l) (V := fun _ => V x) continuous_const)
    (h.integrable S η (.inl l) (V := fun y => V y - V x) (hV.continuous.sub continuous_const))]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [density,Pi.sub_apply,mul_sub,sub_mul,Finset.sum_sub_distrib,add_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux
end
