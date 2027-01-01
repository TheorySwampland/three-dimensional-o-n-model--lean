module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Flux.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Force
import Mathlib.Tactic.Positivity

/-! For a homogeneous conserved slice, vanishing of all central one-leg fluxes implies vanishing of the rigid action on every separated magnetic configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Flux

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Stress (magneticExtension Tensor wardPartial wardPartial_apply)
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (has_scale flow_outer polarize polarize_single)
open Stress.Multiple.Expansion (outerState)
open Stress.Visible.Spin (Family)
open Stress.WardFlux
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d r t s : ℝ} {n : ℕ}
    {x : Point 2} {y : Config 2 n} {v : Space G Δ} {V : Family (Space G Δ)}
    {a b i j : Fin 3}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)


open Stress.WardFlux.Single
open Stress.Insertion.Radial.Mirror (RigidZero killing_rigid)

def velocity (R : Tensor) (v x : Point 2) : Point 2 := R.mulVec x + v

def Central (G : ScalarStressKernel 2 (Fin 2)) (Δ d : ℝ) (V : Family (Space G Δ)) : Prop :=
  ∀ {n : ℕ} (i : Fin 2) (l : Fin n → Fin 2) (z : Config 2 n), Good z →
    ∀ R : Tensor, R.transpose = -R → ∀ v : Point 2,
      localCharge (kernel G Δ d V) (Fin.cons i l) (Fin.cons 0 (inversion ∘ z))
        (velocity R v) (bell 4 0) = 0

theorem velocity_move (ht : 0 < t) (p v x : Point 2) (R : Tensor) :
    velocity (t⁻¹ • R) (R.mulVec p + v) (move t p x) = velocity R v x := by
  rw [velocity,move,Matrix.smul_mulVec,Matrix.mulVec_smul,inv_smul_smul₀ ht.ne',
    Matrix.mulVec_sub,← add_assoc,sub_add_cancel]
  rfl

variable (h : Slice G Δ d V) (hz : Central G Δ d V)
include hc hb h hz

theorem isolate (l : Fin n → Fin 2) (hy : Function.Injective y) (i : Fin n)
    {R : Tensor} (hR : R.transpose = -R) (v : Point 2) :
    ∃ g, Captures g y i ∧ localCharge (kernel G Δ d V) l y (velocity R v) g = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨t,z,ht,hg,he⟩ := recenter hy i
    have h₁ : Captures (bell 4 0) (move t (y i) ∘ y ∘ Equiv.swap 0 i) 0 := by
      rw [he]
      exact interior_bell hg
    have h₂ := pull ht (y i) (Equiv.swap 0 i) 0 h₁
    rw [Equiv.swap_apply_left] at h₂
    refine ⟨_,h₂,?_⟩
    have hu := transport hc hb h l hy ht (y i) (Equiv.swap 0 i) h₁
      (fun x => velocity_move ht (y i) v x R)
    have hs : (t⁻¹ • R).transpose = -(t⁻¹ • R) := by
      rw [Matrix.transpose_smul,hR,smul_neg]
    rw [he,permute_mark,hz _ _ _ hg _ hs,mul_zero] at hu
    exact (mul_eq_zero.mp hu.symm).resolve_left (by positivity)

theorem bundles (l : Fin n → Fin 2) (hy : Function.Injective y)
    (g : RealTest) (hg : HasCompactSupport ⇑g) (hf : ∀ i, ∀ᶠ x in 𝓝 (y i), g x = g (y i))
    {R : Tensor} (hR : R.transpose = -R) (v : Point 2) :
    localCharge (kernel G Δ d V) l y (velocity R v) g = 0 := by
  choose u hu he using fun i => isolate hc hb h hz l hy i hR v
  have hm : ContDiff ℝ ∞ (velocity R v) := by
    refine contDiff_pi.mpr fun i => ?_
    simp only [velocity,Pi.add_apply,Matrix.mulVec,dotProduct]
    fun_prop
  rw [(h.kernel_fields hc hb).bundle l hy hm (killing_rigid hR v) (g.smooth _) hg
    (c := fun i => g (y i)) hf hu]
  exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (he i)

theorem rigid : RigidZero G Δ V := by
  intro m l y hy g hg hf R hR v r hr hd
  have he := bundles hc hb h hz l hy g hg hf hR v
  refine mul_left_cancel₀ (Real.rpow_pos_of_pos hr (d-3)).ne' ?_
  rw [mul_zero,← he,localCharge,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [current,velocity,Pi.add_apply,Finset.sum_mul,Finset.mul_sum,kernel_entry]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show fderiv ℝ g x (axis a) = wardPartial ℝ a g x from (wardPartial_apply a g x).symm]
  by_cases ha : wardPartial ℝ a g x = 0
  · simp [ha]
  rw [read_eq hc hb (h.mode a b) l (separated hy (hd x a ha)) hr (hd x a ha),
    sample_eq hr,mul_assoc,mul_assoc,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Flux
end
