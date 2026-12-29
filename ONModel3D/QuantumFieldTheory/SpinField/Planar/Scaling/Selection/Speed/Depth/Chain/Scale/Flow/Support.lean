module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Mask
import Mathlib.Tactic.Ring

/-! Iterating the conditional block law and its derivative only
uses the original fine box of the observed coarse window.
Color covariance survives these exact masked updates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow

open Critical StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Recovery.Layer.Band (Tree)
open Recovery.Layer.Band.Tree (combine child grid)
open Recovery.Letter Recovery.Letter.Restart
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

private theorem radius_child (m r n : ℕ) :
    radius m (combine r m) n = radius m r (n+1) := by
  induction n with
  | zero =>
    change combine r m = combine m r
    unfold combine width
    ring
  | succ n ih => simp only [radius,ih]

theorem support {A : Type} [Fintype A] {m : ℕ}
    (K : Site → Word A m → Law A) (P : Ω → Site → Law A) (V : Ω → Site → A → ℝ)
    {S : Set Site} (n r : ℕ)
    (hp : ∀ i ∈ box (radius m r n), ∀ a, DependsOn (fun σ => (P σ i).mass a) S)
    (hv : ∀ i ∈ box (radius m r n), ∀ a, DependsOn (fun σ => V σ i a) S)
    {i : Site} (hi : i ∈ box r) (a : A) :
    DependsOn (fun σ => ((Tree.push K)^[n] (P σ) i).mass a) S ∧
      DependsOn (fun σ => drive K (P σ) (V σ) n i a) S := by
  induction n generalizing r i a with
  | zero => exact ⟨hp i hi a,hv i hi a⟩
  | succ n ih =>
    have hp' : ∀ i ∈ box (radius m (combine r m) n), ∀ a,
        DependsOn (fun σ => (P σ i).mass a) S := by
      simpa only [radius_child] using hp
    have hv' : ∀ i ∈ box (radius m (combine r m) n), ∀ a,
        DependsOn (fun σ => V σ i a) S := by
      simpa only [radius_child] using hv
    have hs (j : ↥(box m)) (a : A) := ih (combine r m) hp' hv'
      (grid r m (⟨i,hi⟩,j)).property a
    have hlaws {σ τ : Ω} (hστ : ∀ x ∈ S, σ x = τ x) :
        (fun j : ↥(box m) => (Tree.push K)^[n] (P σ) (child m i j)) =
          (fun j : ↥(box m) => (Tree.push K)^[n] (P τ) (child m i j)) := by
      funext j
      ext b
      exact (hs j b).1 hστ
    constructor
    · intro σ τ hστ
      simp only [Function.iterate_succ_apply',Tree.push,hlaws hστ]
    · intro σ τ hστ
      have hvel :
          (fun j : ↥(box m) => drive K (P σ) (V σ) n (child m i j)) =
            (fun j : ↥(box m) => drive K (P τ) (V τ) n (child m i j)) := by
        funext j b
        exact (hs j b).2 hστ
      simp only [drive,hlaws hστ,hvel]

theorem support_origin {A : Type} [Fintype A] {m : ℕ}
    (K : Site → Word A m → Law A) (P : Ω → Site → Law A) (V : Ω → Site → A → ℝ)
    {S : Set Site} (n : ℕ)
    (hp : ∀ i ∈ box (radius m 0 n), ∀ a, DependsOn (fun σ => (P σ i).mass a) S)
    (hv : ∀ i ∈ box (radius m 0 n), ∀ a, DependsOn (fun σ => V σ i a) S)
    (a : A) :
    DependsOn (fun σ => ((Tree.push K)^[n] (P σ) 0).mass a) S ∧
      DependsOn (fun σ => drive K (P σ) (V σ) n 0 a) S :=
  support K P V n 0 hp hv (mem_box_norm.mpr (by simp)) a

theorem push_carries {I A J : Type} [Fintype I] [Fintype A] [Fintype J]
    {x y : Site → Law (A × Tag.Bits)} {c : Tag.Color}
    (h : ∀ i, c.Carries (Tag.marginal (x i)) (Tag.marginal (y i)))
    (ψ : RealTest) (f : I → RealTest) (R : Tag.Vector I → Law A)
    (e : Tag.Gain) (freq : ℝ) (g : J → RealTest) (m : ℕ) (z t : ℝ)
    (n : ℕ) (i : Site) :
    let K := Mask.update ψ f R e freq g m z t
    c.Carries (Tag.marginal ((Tree.push K)^[n] x i)) (Tag.marginal ((Tree.push K)^[n] y i)) := by
  dsimp only
  rw [Mask.update_eq]
  induction n generalizing i with
  | zero => exact h i
  | succ n ih =>
    simp only [Function.iterate_succ_apply',Tag.push_marginal]
    exact Tag.Color.Carries.bind (fun j => ih (child m i j)) (Tag.transmit_move _ _ m z c t e freq)

theorem push_color {I A J : Type} [Fintype I] [Fintype A] [Fintype J] {P : Ω → Site → Law (A × Tag.Bits)}
    (h : ∀ c : Tag.Color, ∀ U, c.Acts U → ∀ σ i,
      c.Carries (Tag.marginal (P σ i)) (Tag.marginal (P (rotateConfig U σ) i)))
    (ψ : RealTest) (f : I → RealTest) (R : Tag.Vector I → Law A)
    (e : Tag.Gain) (freq : ℝ) (g : J → RealTest) (m : ℕ) (z t : ℝ) (n : ℕ) :
    ∀ c : Tag.Color, ∀ U, c.Acts U → ∀ σ i,
      let K := Mask.update ψ f R e freq g m z t
      c.Carries (Tag.marginal ((Tree.push K)^[n] (P σ) i))
        (Tag.marginal ((Tree.push K)^[n] (P (rotateConfig U σ)) i)) :=
  fun c U hU σ i => push_carries (h c U hU σ) ψ f R e freq g m z t n i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow
end
