module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Influence

/-! Signed permutations act on the normalized slots and on every
private draw used to resample them. The padded center is irrelevant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry

open Critical Meet.Restart
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A : Type} [Fintype A] {q r n : ℕ} {ψ : RealTest}
    {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {ρ : Group3 →* Equiv.Perm A} {g : ↥(box n) → RealTest}
    {e : Tag.Gain} {freq t L H ξ : ℝ}

private theorem resampled {I J : Type} [Fintype I] [Fintype J]
    {F D : (Tag.Slot I J → ℝ) → Law (A × Tag.Bits)}
    {u : Recovery.Letter.Restart.Symmetry.Signed (Tag.Slot I J)}
    {v : Equiv.Perm (A × Tag.Bits)}
    (h : Approximation F L H ξ D) (hv : u.Compatible F v) : u.Compatible D v := by
  obtain ⟨k,_,s,_,rfl⟩ := h.sampled
  exact Recovery.Letter.Restart.Symmetry.Signed.harmonic hv k s

theorem kernel (h : Adapted f R ρ) (hψ : Invariant ψ) (hg : Arranged g)
    {D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits)}
    (hD : Approximation (Normalize.table ↥(box n) t (Tag.channel e R freq)) L H ξ D)
    (m : ℕ) (z : ℝ) (u : Group3) :
    let K := Lookup.channel ψ f g m z D
    ∀ x i a, (K.rule (K.input (Layer.relabel (site u.1) (bits ρ u) x) i)).mass
      ((bits ρ u).symm a) = (K.rule (K.input x (site u.1 i))).mass a := by
  intro K x i a
  let a₀ := Classical.choice (D 0).nonempty
  let w := Tagged.Omit.pad (m := m) a₀ (K.input x (site u.1 i))
  let y := Layer.relabel (site u.1) (bits ρ u) x
  let w' := Tagged.Omit.pad (m := m) a₀ (K.input y i)
  have hw (d : ↥(box m)) (hd : d.val ≠ 0) :
      w' d = (tagged (ρ u) u.2).symm (w (digit u.1 m d)) := by
    have hh : (digit u.1 m d).val ≠ 0 := by
      change site u.1 d.val ≠ 0
      exact fun hv => hd ((site u.1).injective (hv.trans (Tagged.Omit.site_zero u.1).symm))
    unfold w w' Tagged.Omit.pad
    rw [dite_eq_right hd,dite_eq_right hh]
    change (bits ρ u).symm (x (site u.1 (width m • i + d.val))) =
      (bits ρ u).symm (x (width m • site u.1 i + site u.1 d.val))
    rw [site_add,Tagged.Omit.site_mul]
  have hs := signals ψ f g m z (u := u.1) (v := ρ u) (s := u.2)
    (p := row q r u.1) (q := digit u.1 n) (hψ u.1) (h.profile u.1) (hg u.1) w w' hw
  let F := Draw.signals m (Tag.mark (A := A)) z
    (Recovery.Letter.Restart.Mask.coefficient m (Tag.menu ψ f) g) (Stair.color _ Prod.snd)
  change (D (F w')).mass ((bits ρ u).symm a) = (D (F w)).mass a
  dsimp only at hs
  unfold F
  rw [hs]
  exact resampled hD (normalize (h.tagged u e freq)
    (Recovery.Letter.Restart.Symmetry.Signed.pair (digit u.1 n) u.2) t) _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry
