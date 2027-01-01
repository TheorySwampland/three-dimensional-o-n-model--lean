module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Flux.Bell
import Mathlib.Tactic.Ring

/-! Transport a rigid flux to a fixed shell. The factor is computed before restricting to translations or rotations. -/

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

include hc hb in
theorem transport (h : Slice G Δ d V) (l : Fin n → Fin 2)
    (hy : Function.Injective y) (ht : 0 < t) (p : Point 2)
    (e : Equiv.Perm (Fin n)) {k : Fin n} {g : Point 2 → ℝ}
    (hg : Captures g (move t p ∘ y ∘ e) k)
    {U W : Point 2 → Point 2} (hu : ∀ x, W (move t p x) = U x) :
    t * localCharge (kernel G Δ d V) (l ∘ e) (move t p ∘ y ∘ e) W g =
      t^3 * t^(-((n:ℝ)*Δ+d)) * localCharge (kernel G Δ d V) l y U (g ∘ move t p) := by
  rw [localCharge,localCharge,move_integral _ p ht,← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [current,Finset.sum_mul,Finset.mul_sum,move_deriv hg.smooth,hu]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hx : x ∈ tsupport (fderiv ℝ (g ∘ move t p))
  · have hd := (pull ht p e k hg).gradient hy x hx
    rw [kernel_entry,kernel_entry,move_read hc hb (h.mode a b) l hd ht]
    ring
  have hz := congrArg (fun F : Point 2 →L[ℝ] ℝ => F (axis a))
    (image_eq_zero_of_notMem_tsupport hx)
  change fderiv ℝ (g ∘ move t p) x (axis a) = 0 at hz
  rw [move_deriv hg.smooth] at hz
  simp only [(mul_eq_zero.mp hz).resolve_left ht.ne',mul_zero]

theorem recenter {y : Config 2 (n+1)} (hy : Function.Injective y) (i : Fin (n+1)) :
    ∃ (t : ℝ) (z : Config 2 n), 0 < t ∧ Good z ∧
      move t (y i) ∘ y ∘ Equiv.swap 0 i = Fin.cons 0 (inversion ∘ z) := by
  let w := Stress.WardFlux.recenter i y
  obtain ⟨t,ht,hd⟩ := has_scale (recenter_distinct hy i)
  have hi := magnify_injective (p := (0,w)) ht (Fin.cons_injective_iff.mp
    (recenter_distinct hy i)).2
  let L := magnify t (0,w)
  have hz : Good (inversion ∘ L) := (external (fun _ => 0) hi hd).good
  refine ⟨t,_,ht,hz,?_⟩
  funext j
  cases j using Fin.cases with
  | zero => simp [move]
  | succ j =>
    simp only [Function.comp_apply,Fin.cons_succ,inv_twice,L,magnify,sub_zero]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Flux
end
