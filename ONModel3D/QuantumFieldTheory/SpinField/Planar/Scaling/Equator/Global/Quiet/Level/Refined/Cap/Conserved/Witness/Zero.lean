module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Witness.Normal
import Mathlib.Tactic.Ring

/-! If the normal component vanishes at unit separation then every same-colour stress reading vanishes, by rotation, translation and the freedom to shrink a radial chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Witness

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress (Tensor magneticExtension)
open Stress.Geometry Stress.Insertion.Radial
open Stress.Visible.Spin (Family)
open Equator.Rigid (normalizedKernel)
open Selection.Letter.Packet.Field.Radial (System)
open Selection.Network.Eliminate.Origin.Cap.Traction (SpinTwo)
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ r : ℝ} {m : Fin 2}
    {x : Config 2 2} {p : Point 2} {B : Tensor}
    {T : Family (Primary G Δ 3)} {Q : FieldLaw 2}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
local notation "G₀" => magneticExtension (normalizedKernel Q)


open Stress.Insertion.Radial.Mirror (values active active_single evaluate evaluate_formula
  distant_scale)
open Stress.Visible.Spin (Covariant)
open Equator.Rigid.Special.Parity (rotate)
open Stress.WardFlux (entry)

variable (hT : SpinTwo G Δ (values T)) (ht : Covariant (angles hc hb 3) T)
    (hz : profile (T 2 2).val m reference = 0)

include hc hb hT ht hz

theorem small_zero (hx : small x) (i j : Fin 3) :
    profile (T i j).val m x = 0 := by
  obtain ⟨B,hB,he,_⟩ := turn_exists (diff_ne hx.1)
  rw [profile_reduce hc hb _ m hx hB he]
  apply mul_eq_zero_of_right
  have hh : spatial G Δ B.transpose (T i j).val = rotate B.transpose (values T) i j :=
    hT.turn B.transpose (Ward.Spin.transpose hB) i j
  rw [hh,profile,Equator.Rigid.Special.Parity.rotate]
  have hf (a b) := reference_zero hc hb ht hz a b
  unfold profile at hf
  simp only [sum_inner,real_inner_smul_left,values,hf,mul_zero,Finset.sum_const_zero]

theorem entry_zero (x : Config 2 2) (i j : Fin 3) (p : Point 2) :
    entry (active G Δ (values T)) (fun _ => m) x i j p = 0 := by
  rw [entry,active_single,values]
  by_cases h : Function.Injective (Fin.cons p x)
  · have hd (a) : x a ≠ p := fun he => (Fin.cons_injective_iff.mp h).1 ⟨a,he⟩
    obtain ⟨t,hr,he⟩ := ((eventually_gt_atTop (0:ℝ)).and (distant_scale hd)).exists
    let y := magnify t (p,x)
    have hy (a) : 1 < radius (y a) := lt_trans (by norm_num) (he a)
    have hs : small (inversion ∘ y) := by
      refine ⟨(external (fun _ => m) (magnify_injective (p := (p,x)) hr
        (Fin.cons_injective_iff.mp h).2) hy).good,?_⟩
      intro a
      rw [Function.comp_apply,inv_radius (exterior_ne hy a),← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) (he a)
    have hm := small_zero hc hb hT ht hz hs i j
    unfold profile word at hm
    rw [evaluate_formula hc hb (T i j).property.1 _ (p := (p,x)) h hr hy]
    change _ * (_ * ⟪(T i j).val,state _ _ _ (inversion ∘ y)⟫) = _
    rw [hm,mul_zero,mul_zero]
  rw [evaluate,dite_eq_right h]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Witness
end
