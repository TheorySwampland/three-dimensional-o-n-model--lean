module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Joined.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Crossing
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Layer
import Mathlib.Tactic.Ring

/-! Joining one family of legs of two compatible boards leaves precisely
the weights of the assembled layer with the other seam open. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

open Balance.Heat.Board
open Balance.Joint.Column (crossLayer)
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light.Slab
open _root_.Matrix Finset
open scoped Classical Kronecker

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {d : Double X} {e : Double Y} {f : Fin 2 → Z → Z}
    {E₀ : d.Site ⊕ e.Site ≃ Z} {γ : ∀ j, d.Cut j ≃ e.Cut j}

private theorem sum_fintype {I : Type} (a b : Fintype I) (F : I → ℝ) :
    (∑ i ∈ @Finset.univ _ a, F i) = ∑ i ∈ @Finset.univ _ b, F i :=
  congrArg (fun s : Fintype I => ∑ i ∈ @Finset.univ _ s, F i) (Subsingleton.elim a b)

omit [Fintype Z] in
private theorem paired_legs (n : ℕ) (E : d.Site ⊕ e.Site ≃ Z) [Fintype Z]
    (x y : d.SpinTable n × e.SpinTable n) :
    Layer.legs n (state n E x) (state n E y) =
      Layer.legs n x.1 y.1 * Layer.legs n x.2 y.2 := by
  unfold Layer.legs
  rw [← E.prod_comp (fun z => Layer.gram n (state n E x z) (state n E y z)),Fintype.prod_sum_type]
  simp only [state_left,state_right]

set_option maxHeartbeats 600000 in
theorem joined [DecidableEq Z] (h : Compatible d e f E₀ γ) (n : ℕ)
    (p : d.Ports n 0 × d.Ports n 0) :
    let L (k : d.Cut 0) := E₀ (.inl (d.bind 0 k))
    let R (k : d.Cut 0) := E₀ (.inr (e.bind 0 (γ 0 k)))
    crossLayer (d.layer n) (e.layer n ∘ ports n γ) p =
      (opened n f L R p).submatrix (state n E₀) (state n E₀) := by
  classical
  let _ : DecidableEq Z := Classical.decEq Z
  let L (k : d.Cut 0) := E₀ (.inl (d.bind 0 k))
  let R (k : d.Cut 0) := E₀ (.inr (e.bind 0 (γ 0 k)))
  let c (x : Z → Angular.Bits n) : ℝ :=
    ((Fintype.card (Z → Angular.Bits n) : ℝ)⁻¹ *
      (Kernel.half betaChi (Angular.canonical n) (f 0) (f 1) x)^2) /
      Kernel.vertical betaChi (Angular.canonical n) (x ∘ L) (x ∘ R)
  have hl (x : d.SpinTable n × e.SpinTable n) :
      state n E₀ x ∘ L = x.1 ∘ d.bind 0 := funext (fun k => state_left n E₀ x (d.bind 0 k))
  have hr (x : d.SpinTable n × e.SpinTable n) :
      state n E₀ x ∘ R = x.2 ∘ e.bind 0 ∘ γ 0 :=
    funext (fun k => state_right n E₀ x (e.bind 0 (γ 0 k)))
  have hc (u : d.SpinTable n) (v : e.SpinTable n) :
      d.weight n u * e.weight n v *
        (∑ q : d.Ports n 1, Layer.legs n (u ∘ d.bind 1) q *
          Layer.legs n (v ∘ e.bind 1 ∘ γ 1) q) = c (state n E₀ (u,v)) := by
    have hw := h.horizontal_weight n u v
    rw [openLegs_ports] at hw
    dsimp only [c]
    rw [hl,hr]
    have hz : 0 < Kernel.vertical betaChi (Angular.canonical n) (u ∘ d.bind 0) (v ∘ e.bind 0 ∘ γ 0) :=
      Finset.prod_pos (fun _ _ => Real.exp_pos _)
    have hlegs : (∑ q : d.Ports n 1, Layer.legs n (u ∘ d.bind 1) q *
        Layer.legs n (v ∘ e.bind 1 ∘ γ 1) q) =
        Kernel.vertical betaChi (Angular.canonical n) (u ∘ d.bind 1) (v ∘ e.bind 1 ∘ γ 1) :=
      (sum_fintype _ _ _).trans (Layer.legs_eq (X := d.Cut 1) n
        (u ∘ d.bind 1) (v ∘ e.bind 1 ∘ γ 1))
    apply (eq_div_iff hz.ne').2
    rw [hlegs,mul_assoc (d.weight n u * e.weight n v)]
    exact hw
  have hp (v : e.SpinTable n) (q : d.Ports n 1) :
      Layer.openLegs n (e.bind 1) (e.bind 0) v (ports n γ (q,p.2)) =
        Layer.legs n (v ∘ e.bind 1 ∘ γ 1) q * Layer.legs n (v ∘ e.bind 0 ∘ γ 0) p.2 := by
    change Layer.legs n (v ∘ e.bind 1) (q ∘ (γ 1).symm) *
      Layer.legs n (v ∘ e.bind 0) (p.2 ∘ (γ 0).symm) = _
    rw [legs_relabel,legs_relabel]
    rfl
  change crossLayer (d.layer n) (e.layer n ∘ ports n γ) p =
    (opened n f L R p).submatrix (state n E₀) (state n E₀)
  ext i j
  let F (x : Z → Angular.Bits n) : ℝ :=
    c x * (Layer.legs n (x ∘ L) p.1 * Layer.legs n (x ∘ R) p.2) *
      Layer.legs n x (state n E₀ i) * Layer.legs n x (state n E₀ j)
  simp only [crossLayer,Matrix.sum_apply,Function.comp_apply,Matrix.submatrix_apply,
    opened,Matrix.of_apply]
  change (∑ q : d.Ports n 1, (d.layer n (q,p.1) ⊗ₖ e.layer n (ports n γ (q,p.2))) i j) =
    ∑ x, F x
  rw [← (state n E₀).sum_comp F,Fintype.sum_prod_type]
  simp only [kroneckerMap_apply,Double.layer,Layer.layer,Matrix.of_apply,Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  calc
    _ = (d.weight n u * e.weight n v *
        (∑ q : d.Ports n 1, Layer.legs n (u ∘ d.bind 1) q *
          Layer.legs n (v ∘ e.bind 1 ∘ γ 1) q)) *
        (Layer.legs n (u ∘ d.bind 0) p.1 * Layer.legs n (v ∘ e.bind 0 ∘ γ 0) p.2) *
        (Layer.legs n u i.1 * Layer.legs n v i.2) *
        (Layer.legs n u j.1 * Layer.legs n v j.2) := by
      simp only [hp]
      simp only [Layer.openLegs,Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ => by ring
    _ = F (state n E₀ (u,v)) := by
      rw [hc]
      simp only [F,hl,hr,paired_legs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
