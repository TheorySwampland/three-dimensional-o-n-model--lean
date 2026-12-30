module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Row.Splice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Assemble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Physical
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Physical
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Joined
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Layer
import Mathlib.Tactic.Ring

/-! Match the thermally joined physical seam to the torus with a common coordinate change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Row

open _root_.Matrix
open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Balance.Joint
open Planar.Recovery.Plane.Pressure.Thermal.Joint (length)
open Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
open Planar.Recovery.Plane.Pressure.Thermal.Pillow (alternate four)
open scoped Classical Kronecker Matrix.Norms.L2Operator

variable (β : Length.Band)

open Planar.Recovery.Plane.Balance.Heat.Board.Pillow (surface)
open Planar.Recovery.Plane.Balance.Joint.Column (crossLayer)
open Planar.Recovery.Plane.Pressure.Thermal.Joint (Compatible state state_left state_right ports whole wholeEquiv whole_step pairing atlas compatible)
open Finset

section

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {d : Double X} {e : Double Y} {f : Fin 2 → Z → Z}
    {E₀ : d.Site ⊕ e.Site ≃ Z} {γ : ∀ j, d.Cut j ≃ e.Cut j}

omit [Fintype Z] in
private theorem paired_legs (n : ℕ) (E : d.Site ⊕ e.Site ≃ Z) [Fintype Z]
    (x y : d.SpinTable n × e.SpinTable n) :
    Strip.Board.Layer.legs β n (state n E x) (state n E y) =
      Strip.Board.Layer.legs β n x.1 y.1 * Strip.Board.Layer.legs β n x.2 y.2 := by
  unfold Strip.Board.Layer.legs
  rw [← E.prod_comp (fun z => Strip.Board.Layer.gram β n (state n E x z) (state n E y z)),Fintype.prod_sum_type]
  simp only [state_left,state_right]

set_option maxHeartbeats 600000 in
theorem joined [DecidableEq Z] (h : Compatible d e f E₀ γ) (n : ℕ)
    (p : d.Ports n 0 × d.Ports n 0) :
    let L (k : d.Cut 0) := E₀ (.inl (d.bind 0 k))
    let R (k : d.Cut 0) := E₀ (.inr (e.bind 0 (γ 0 k)))
    crossLayer (Strip.Board.Double.layer β d n) (Strip.Board.Double.layer β e n ∘ ports n γ) p =
      (opened β n f L R p).submatrix (state n E₀) (state n E₀) := by
  classical
  let _ : DecidableEq Z := Classical.decEq Z
  let L (k : d.Cut 0) := E₀ (.inl (d.bind 0 k))
  let R (k : d.Cut 0) := E₀ (.inr (e.bind 0 (γ 0 k)))
  let c (x : Z → Angular.Bits n) : ℝ :=
    ((Fintype.card (Z → Angular.Bits n) : ℝ)⁻¹ *
      (Kernel.half (β : ℝ) (Angular.canonical n) (f 0) (f 1) x)^2) /
      Kernel.vertical (β : ℝ) (Angular.canonical n) (x ∘ L) (x ∘ R)
  have hl (x : d.SpinTable n × e.SpinTable n) :
      state n E₀ x ∘ L = x.1 ∘ d.bind 0 := funext (fun k => state_left n E₀ x (d.bind 0 k))
  have hr (x : d.SpinTable n × e.SpinTable n) :
      state n E₀ x ∘ R = x.2 ∘ e.bind 0 ∘ γ 0 :=
    funext (fun k => state_right n E₀ x (e.bind 0 (γ 0 k)))
  have hc (u : d.SpinTable n) (v : e.SpinTable n) :
      Strip.Board.Double.weight β d n u * Strip.Board.Double.weight β e n v *
        (∑ q : d.Ports n 1, Strip.Board.Layer.legs β n (u ∘ d.bind 1) q *
          Strip.Board.Layer.legs β n (v ∘ e.bind 1 ∘ γ 1) q) = c (state n E₀ (u,v)) := by
    have hw := Strip.Joint.horizontal_weight β h n u v
    rw [openLegs_ports] at hw
    dsimp only [c]
    rw [hl,hr]
    have hz : 0 < Kernel.vertical (β : ℝ) (Angular.canonical n) (u ∘ d.bind 0) (v ∘ e.bind 0 ∘ γ 0) :=
      Finset.prod_pos (fun _ _ => Real.exp_pos _)
    have hlegs : (∑ q : d.Ports n 1, Strip.Board.Layer.legs β n (u ∘ d.bind 1) q *
        Strip.Board.Layer.legs β n (v ∘ e.bind 1 ∘ γ 1) q) =
        Kernel.vertical (β : ℝ) (Angular.canonical n) (u ∘ d.bind 1) (v ∘ e.bind 1 ∘ γ 1) :=
      (sum_fintype _ _ _).trans (Strip.Board.Layer.legs_eq β (X := d.Cut 1) n
        (u ∘ d.bind 1) (v ∘ e.bind 1 ∘ γ 1))
    apply (eq_div_iff hz.ne').2
    rw [hlegs,mul_assoc (Strip.Board.Double.weight β d n u * Strip.Board.Double.weight β e n v)]
    exact hw
  have hp (v : e.SpinTable n) (q : d.Ports n 1) :
      Strip.Board.Layer.openLegs β n (e.bind 1) (e.bind 0) v (ports n γ (q,p.2)) =
        Strip.Board.Layer.legs β n (v ∘ e.bind 1 ∘ γ 1) q * Strip.Board.Layer.legs β n (v ∘ e.bind 0 ∘ γ 0) p.2 := by
    change Strip.Board.Layer.legs β n (v ∘ e.bind 1) (q ∘ (γ 1).symm) *
      Strip.Board.Layer.legs β n (v ∘ e.bind 0) (p.2 ∘ (γ 0).symm) = _
    rw [Strip.Joint.legs_relabel,Strip.Joint.legs_relabel]
    rfl
  change crossLayer (Strip.Board.Double.layer β d n) (Strip.Board.Double.layer β e n ∘ ports n γ) p =
    (opened β n f L R p).submatrix (state n E₀) (state n E₀)
  ext i j
  let F (x : Z → Angular.Bits n) : ℝ :=
    c x * (Strip.Board.Layer.legs β n (x ∘ L) p.1 * Strip.Board.Layer.legs β n (x ∘ R) p.2) *
      Strip.Board.Layer.legs β n x (state n E₀ i) * Strip.Board.Layer.legs β n x (state n E₀ j)
  simp only [crossLayer,Matrix.sum_apply,Function.comp_apply,Matrix.submatrix_apply,
    opened,Matrix.of_apply]
  change (∑ q : d.Ports n 1, (Strip.Board.Double.layer β d n (q,p.1) ⊗ₖ Strip.Board.Double.layer β e n (ports n γ (q,p.2))) i j) =
    ∑ x, F x
  rw [← (state n E₀).sum_comp F,Fintype.sum_prod_type]
  simp only [kroneckerMap_apply,Strip.Board.Double.layer,Layer.layer,Matrix.of_apply,Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  calc
    _ = (Strip.Board.Double.weight β d n u * Strip.Board.Double.weight β e n v *
        (∑ q : d.Ports n 1, Strip.Board.Layer.legs β n (u ∘ d.bind 1) q *
          Strip.Board.Layer.legs β n (v ∘ e.bind 1 ∘ γ 1) q)) *
        (Strip.Board.Layer.legs β n (u ∘ d.bind 0) p.1 * Strip.Board.Layer.legs β n (v ∘ e.bind 0 ∘ γ 0) p.2) *
        (Strip.Board.Layer.legs β n u i.1 * Strip.Board.Layer.legs β n v i.2) *
        (Strip.Board.Layer.legs β n u j.1 * Strip.Board.Layer.legs β n v j.2) := by
      simp only [hp]
      simp only [Strip.Board.Layer.openLegs,Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ => by ring
    _ = F (state n E₀ (u,v)) := by
      rw [hc]
      simp only [F,hl,hr,paired_legs]

end

set_option maxHeartbeats 1400000 in
theorem physical (n : ℕ) (d a b c : ℕ+) :
    let W := alternate d a
    let H := alternate b c
    let Y := length H
    let D := surface W H four
    let E := surface W H (fourᶜ)
    let γ := pairing W H (A := four) (B := fourᶜ) (fun _ => Finset.mem_compl)
    ∃ (O : Type) (_ : Fintype O) (τ : D.Cut 0 ⊕ O ≃ Rim Y)
      (σ : D.SpinTable n × E.SpinTable n ≃ (World d a Y → Angular.Bits n)),
      ∀ p : D.Ports n 0 × D.Ports n 0, crossLayer (Strip.Board.Double.layer β D n) (Strip.Board.Double.layer β E n ∘ ports n γ) p =
        (opened β n (drift (length W) Y) (left d a Y ∘ pin d Y ∘ τ ∘ Sum.inl)
          (right d a Y ∘ pin a Y ∘ mate Y ∘ τ ∘ Sum.inl) p).submatrix σ σ := by
  let W := alternate d a
  let H := alternate b c
  let Y := length H
  let D := surface W H four
  let E := surface W H (fourᶜ)
  let γ := pairing W H (A := four) (B := fourᶜ) (fun _ => Finset.mem_compl)
  let α := atlas W H (A := four) (B := fourᶜ) (fun _ => Finset.mem_compl)
  let ρ₀ := wholeEquiv W H
  let ω := state n α
  let ρ := ρ₀.arrowCongr (Equiv.refl (Angular.Bits n))
  let σ := ω.trans ρ
  obtain ⟨O,hO,τ,hτ⟩ := port d a b c
  refine ⟨O,hO,τ,σ,?_⟩
  intro p
  let L (k : D.Cut 0) := α (.inl (D.bind 0 k))
  let R (k : D.Cut 0) := α (.inr (E.bind 0 (γ 0 k)))
  have hL : ρ₀ ∘ L = left d a Y ∘ pin d Y ∘ τ ∘ Sum.inl :=
    funext fun k => (hτ k).1
  have hR : ρ₀ ∘ R = right d a Y ∘ pin a Y ∘ mate Y ∘ τ ∘ Sum.inl :=
    funext fun k => (hτ k).2
  have hj : ∀ j x, ρ₀ ((whole W H).step j x) = drift (length W) Y j (ρ₀ x) :=
    whole_step W H
  have hc : Compatible D E (whole W H).step α γ :=
    compatible W H (A := four) (B := fourᶜ) (fun _ => Finset.mem_compl)
  have hjoin : crossLayer (Strip.Board.Double.layer β D n) (Strip.Board.Double.layer β E n ∘ ports n γ) p =
      (opened β n (whole W H).step L R p).submatrix ω ω :=
    (crossLayer_fintype (Strip.Board.Double.layer β D n) (Strip.Board.Double.layer β E n ∘ ports n γ) p _ _).trans
      (joined β (d := D) (e := E) (f := (whole W H).step) (E₀ := α) (γ := γ) hc n p)
  have hflat : opened β n (whole W H).step L R p =
      (opened β n (drift (length W) Y) (ρ₀ ∘ L) (ρ₀ ∘ R) p).submatrix ρ ρ :=
    opened_relabel β n ρ₀ (whole W H).step (drift (length W) Y) L R p hj
  have hcoords : opened β n (drift (length W) Y) (ρ₀ ∘ L) (ρ₀ ∘ R) p =
      opened β n (drift (length W) Y) (left d a Y ∘ pin d Y ∘ τ ∘ Sum.inl)
        (right d a Y ∘ pin a Y ∘ mate Y ∘ τ ∘ Sum.inl) p :=
    congrArg₂ (fun l r => opened β n (drift (length W) Y) l r p) hL hR
  exact hjoin.trans <| (congrArg (fun M => M.submatrix ω ω) hflat).trans <|
    congrArg (fun M => M.submatrix σ σ) hcoords

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Row
end
