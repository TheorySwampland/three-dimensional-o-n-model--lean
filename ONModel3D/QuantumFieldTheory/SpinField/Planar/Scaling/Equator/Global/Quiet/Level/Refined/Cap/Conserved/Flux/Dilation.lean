module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Flux.Action
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A homogeneous test of degree q reduces the energy of the single-leg charge by exactly q. The change of cutoff uses only separated conservation. -/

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

variable {m : Fin 2} {U : Point 2 → Point 2} {q : ℝ}

def exterior (x : Config 2 n) : Config 2 (n+1) := Fin.cons 0 (inversion ∘ x)

theorem exterior_inj {x : Config 2 n} (hx : Good x) : Function.Injective (exterior x) := by
  refine Fin.cons_injective_iff.mpr ⟨?_,inv_injective.comp hx.1⟩
  rintro ⟨i,hi⟩
  exact inv_ne (hx.2.1 i) hi

theorem scale_exterior {x : Config 2 n} (ht : 0 < t) :
    move t 0 ∘ exterior (t • x) ∘ Equiv.refl _ = exterior x := by
  funext k
  cases k using Fin.cases with
  | zero => simp [exterior,move]
  | succ k =>
    simp only [Function.comp_apply,Equiv.refl_apply,exterior,Fin.cons_succ,Pi.smul_apply,move,
      sub_zero,inv_scale ht,smul_inv_smul₀ ht.ne']

theorem charge_scalar (F : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2)
    (y : Config 2 n) (g : Point 2 → ℝ) (U : Point 2 → Point 2) (t : ℝ) :
    localCharge F l y (t • U) g = t * localCharge F l y U g := by
  rw [localCharge,localCharge,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [current,Finset.sum_mul,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

include hc hb in
theorem scale_charge (h : Slice G Δ d V) (hu : ContDiff ℝ ∞ U) (hk : Killing U)
    (hq : ∀ x, U (t • x) = t^q • U x) {x : Config 2 n} (hx : Good x)
    (ht : UnitRadius t) (l : Fin (n+1) → Fin 2) :
    localCharge (kernel G Δ d V) l (exterior (t • x)) U (bell 4 0) =
      t^(((n+1:ℕ):ℝ)*Δ+d-2-q) * localCharge (kernel G Δ d V) l (exterior x) U (bell 4 0) := by
  have hy := hx.shrink ht.1 ht.2
  have hi := exterior_inj hy
  have hg : Captures (bell 4 0) (move t 0 ∘ exterior (t • x) ∘ Equiv.refl _) 0 := by
    rw [scale_exterior ht.1]
    exact interior_bell hx
  have hm : ∀ z, U (move t 0 z) = (t^q • U) z := by
    intro z
    rw [move,sub_zero,hq,Pi.smul_apply]
  have he := transport hc hb h l hi ht.1 0 (Equiv.refl _) hg hm
  have hh := (h.kernel_fields hc hb).compare l hi hu hk
    (pull ht.1 0 _ _ hg) (interior_bell hy)
  rw [scale_exterior ht.1,charge_scalar,hh] at he
  let L := ((n+1:ℕ):ℝ)*Δ+d
  have hp : t^3 * t^(-L) * t^q * t^(L-2-q) = t := by
    rw [← Real.rpow_natCast,← Real.rpow_add ht.1,← Real.rpow_add ht.1,← Real.rpow_add ht.1,
      show ((3:ℕ):ℝ)+ -L+q+(L-2-q) = 1 by push_cast; ring,Real.rpow_one]
  apply mul_left_cancel₀ (mul_pos (mul_pos (pow_pos ht.1 3)
    (Real.rpow_pos_of_pos ht.1 (-L))) (Real.rpow_pos_of_pos ht.1 q)).ne'
  rw [mul_assoc _ (t^q),← he,← mul_assoc,hp]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Flux
end
