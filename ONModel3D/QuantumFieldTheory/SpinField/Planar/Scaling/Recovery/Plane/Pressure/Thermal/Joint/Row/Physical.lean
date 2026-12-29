module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Port
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Joined
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Rejoin

/-! The joined layer in flat torus coordinates retains the port labels
shared with the four columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

open _root_.Matrix
open Balance.Heat.Board.Pillow (surface)
open Balance.Joint.Column (crossLayer)
open Pressure.Thermal.Pillow (alternate four)
open Scaling.Equator.Loop.Time.Light.Slab
open scoped Classical

def drift (q y : ℕ+) (j : Fin 2) (x : Flat.Section q y) : Flat.Section q y :=
  x + ![(1,0),(0,1)] j

private theorem crossLayer_fintype {I J U K : Type}
    (A : U × K → Matrix I I ℝ) (B : U × K → Matrix J J ℝ) (p : K × K)
    (a b : Fintype U) : @crossLayer I J U K a A B p = @crossLayer I J U K b A B p :=
  congrArg (fun s : Fintype U => @crossLayer I J U K s A B p) (Subsingleton.elim a b)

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
      ∀ p : D.Ports n 0 × D.Ports n 0, crossLayer (D.layer n) (E.layer n ∘ ports n γ) p =
        (opened n (drift (length W) Y) (left d a Y ∘ pin d Y ∘ τ ∘ Sum.inl)
          (right d a Y ∘ pin a Y ∘ mate Y ∘ τ ∘ Sum.inl) p).submatrix σ σ := by
  let W := alternate d a
  let H := alternate b c
  let Y := length H
  let D := surface W H four
  let E := surface W H (fourᶜ)
  let γ := pairing W H (A := four) (B := fourᶜ) (fun _ => Finset.mem_compl)
  let α := atlas W H (A := four) (B := fourᶜ) (fun _ => Finset.mem_compl)
  let β := wholeEquiv W H
  let ω := state n α
  let ρ := β.arrowCongr (Equiv.refl (Angular.Bits n))
  let σ := ω.trans ρ
  obtain ⟨O,hO,τ,hτ⟩ := port d a b c
  refine ⟨O,hO,τ,σ,?_⟩
  intro p
  let L (k : D.Cut 0) := α (.inl (D.bind 0 k))
  let R (k : D.Cut 0) := α (.inr (E.bind 0 (γ 0 k)))
  have hL : β ∘ L = left d a Y ∘ pin d Y ∘ τ ∘ Sum.inl :=
    funext fun k => (hτ k).1
  have hR : β ∘ R = right d a Y ∘ pin a Y ∘ mate Y ∘ τ ∘ Sum.inl :=
    funext fun k => (hτ k).2
  have hj : ∀ j x, β ((whole W H).step j x) = drift (length W) Y j (β x) :=
    whole_step W H
  have hc : Compatible D E (whole W H).step α γ :=
    compatible W H (A := four) (B := fourᶜ) (fun _ => Finset.mem_compl)
  have hjoin : crossLayer (D.layer n) (E.layer n ∘ ports n γ) p =
      (opened n (whole W H).step L R p).submatrix ω ω :=
    (crossLayer_fintype (D.layer n) (E.layer n ∘ ports n γ) p _ _).trans
      (joined (d := D) (e := E) (f := (whole W H).step) (E₀ := α) (γ := γ) hc n p)
  have hflat : opened n (whole W H).step L R p =
      (opened n (drift (length W) Y) (β ∘ L) (β ∘ R) p).submatrix ρ ρ :=
    opened_relabel n β (whole W H).step (drift (length W) Y) L R p hj
  have hcoords : opened n (drift (length W) Y) (β ∘ L) (β ∘ R) p =
      opened n (drift (length W) Y) (left d a Y ∘ pin d Y ∘ τ ∘ Sum.inl)
        (right d a Y ∘ pin a Y ∘ mate Y ∘ τ ∘ Sum.inl) p :=
    congrArg₂ (fun l r => opened n (drift (length W) Y) l r p) hL hR
  exact hjoin.trans <| (congrArg (fun M => M.submatrix ω ω) hflat).trans <|
    congrArg (fun M => M.submatrix σ σ) hcoords

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
