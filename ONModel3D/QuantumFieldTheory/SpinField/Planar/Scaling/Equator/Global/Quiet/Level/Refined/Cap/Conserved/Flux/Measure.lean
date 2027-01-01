module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Divergence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Field
import Mathlib.Tactic.Ring

/-! Use the actual degree of the primary when recentering the exterior chart. This keeps constant and linear charges on their respective energy layers. -/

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


def sample (G : ScalarStressKernel 2 (Fin 2)) (Δ d : ℝ) (l : Fin n → Fin 2)
    (r : ℝ) (x : Point 2) (y : Config 2 n) : Space G Δ →L[ℝ] ℝ :=
  innerSL ℝ (r^((n:ℝ)*Δ+d) • outerState G Δ l (magnify r (x,y)))

def read (G : ScalarStressKernel 2 (Fin 2)) (Δ d : ℝ) (l : Fin n → Fin 2)
    (x : Point 2) (y : Config 2 n) : Space G Δ →L[ℝ] ℝ := by
  classical
  exact if h : Function.Injective (Fin.cons x y)
    then sample G Δ d l (has_scale h).choose x y else 0

theorem sample_eq (hr : 0 < r) (l : Fin n → Fin 2) :
    sample G Δ d l r x y v = r^(d-3) * Stress.Multiple.Expansion.measure G Δ l r x y v := by
  rw [sample,Stress.Multiple.Expansion.measure,innerSL_apply_apply,innerSL_apply_apply,
    real_inner_smul_left,real_inner_smul_left,← mul_assoc,← Real.rpow_add hr]
  congr 2
  ring

include hc hb
theorem grow (hv : Eigen G Δ d v) (l : Fin n → Fin 2) (hy : Function.Injective y)
    (hr : 0 < r) (hd : ∀ i, 1 < radius (magnify r (x,y) i)) (hrs : r ≤ s) :
    sample G Δ d l s x y v = sample G Δ d l r x y v := by
  have hs := hr.trans_le hrs
  let t := r/s
  have ht : UnitRadius t := ⟨div_pos hr hs,(div_le_one hs).mpr hrs⟩
  have he : magnify s (x,y) = t⁻¹ • magnify r (x,y) := by
    funext i
    change s • (y i-x) = (r/s)⁻¹ • r • (y i-x)
    rw [smul_smul,inv_div,div_mul_cancel₀ _ hr.ne']
  have hm : s^((n:ℝ)*Δ+d) * energy Δ n t * t^d = r^((n:ℝ)*Δ+d) := by
    rw [energy_eq Δ n ht.1,mul_assoc,← Real.rpow_add ht.1,← Real.mul_rpow hs.le ht.1.le]
    rw [show s*t = r by exact mul_div_cancel₀ _ hs.ne']
  rw [sample,sample,innerSL_apply_apply,innerSL_apply_apply,he,flow_outer hc hb l
    (magnify_injective (p := (x,y)) hr hy) hd ht,real_inner_smul_left,real_inner_smul_left,
    flow_symm hc hb ht,hv t ht,real_inner_smul_right,real_inner_smul_left,
    ← mul_assoc,← mul_assoc,hm]

theorem read_eq (hv : Eigen G Δ d v) (l : Fin n → Fin 2)
    (h : Function.Injective (Fin.cons x y)) (hr : 0 < r)
    (hd : ∀ i, 1 < radius (magnify r (x,y) i)) :
    read G Δ d l x y v = sample G Δ d l r x y v := by
  rw [read,dite_eq_left h]
  have hy := (Fin.cons_injective_iff.mp h).2
  obtain ⟨hs,he⟩ := (has_scale h).choose_spec
  rcases le_total r (has_scale h).choose with hrs|hsr
  · exact grow hc hb hv l hy hr hd hrs
  exact (grow hc hb hv l hy hs he hsr).symm

theorem formula (hv : Eigen G Δ d v) (l : Fin n → Fin 2) {p : Point 2 × Config 2 n}
    (hp : Function.Injective (Fin.cons p.1 p.2))
    (hr : 0 < r) (hd : ∀ i, 1 < radius (magnify r p i)) :
    read G Δ d l p.1 p.2 v =
      r^((n:ℝ)*Δ+d) * (size Δ (inversion ∘ magnify r p) *
        ⟪v,state G Δ l (inversion ∘ magnify r p)⟫) := by
  rw [read_eq hc hb hv l hp hr hd,sample,innerSL_apply_apply,real_inner_smul_left,
    outerState,real_inner_smul_left,real_inner_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Flux
end
