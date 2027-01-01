module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Flux.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Recenter
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A common affine change of the magnetic points multiplies the charge kernel by its exact homogeneous factor. Permuting the magnetic labels introduces no sign. -/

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

def move (t : ℝ) (p x : Point 2) : Point 2 := t • (x-p)

theorem move_inj (ht : 0 < t) (p : Point 2) : Function.Injective (move t p) :=
  fun _ _ h => sub_left_inj.mp (smul_right_injective _ ht.ne' h)

theorem separated (hy : Function.Injective y)
    (hd : ∀ i, 1 < radius (magnify r (x,y) i)) :
    Function.Injective (Fin.cons x y) := by
  refine Fin.cons_injective_iff.mpr ⟨?_,hy⟩
  rintro ⟨i,hi⟩
  have hu := hd i
  rw [magnify] at hu
  norm_num [hi,radius] at hu

include hc hb in
theorem move_read (hv : Eigen G Δ d v) (l : Fin n → Fin 2)
    (hx : Function.Injective (Fin.cons x y)) (ht : 0 < t)
    (p : Point 2) (e : Equiv.Perm (Fin n)) :
    read G Δ d (l ∘ e) (move t p x) (move t p ∘ y ∘ e) v =
      t^(-((n:ℝ)*Δ+d)) * read G Δ d l x y v := by
  obtain ⟨r,hr,hd⟩ := has_scale hx
  let Y := magnify r (x,y)
  have he : magnify (r/t) (move t p x,move t p ∘ y ∘ e) = Y ∘ e := by
    funext i
    simp only [Y,move,magnify,Function.comp_apply,← smul_sub,smul_smul,
      div_mul_cancel₀ r ht.ne',sub_sub_sub_cancel_right]
  have hi := (Fin.cons_injective_iff.mp hx).2
  have hq : ∀ i, 1 < radius (magnify (r/t) (move t p x,move t p ∘ y ∘ e) i) := by
    rw [he]
    exact fun i => hd (e i)
  have hy := (move_inj ht p).comp (hi.comp e.injective)
  have ho := outer_reindex hc l (magnify_injective (p := (x,y)) hr hi) hd e
  rw [read_eq hc hb hv _ (separated hy hq) (div_pos hr ht) hq,read_eq hc hb hv l hx hr hd,
    sample,sample,he,show outerState G Δ (l ∘ e) (Y ∘ e) = outerState G Δ l Y from ho,
    innerSL_apply_apply,innerSL_apply_apply,real_inner_smul_left,real_inner_smul_left,
    Real.div_rpow hr.le ht.le,Real.rpow_neg ht.le,div_eq_mul_inv,mul_comm _ (_⁻¹),
    mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Flux
end
