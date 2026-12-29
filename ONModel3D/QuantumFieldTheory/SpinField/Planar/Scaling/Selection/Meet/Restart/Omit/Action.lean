module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Normalize.Signals
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Probe

/-! The stochastic update on the erased cell respects the same
signed permutation as the trigonometric terminal letters. The
padding value at the origin is never used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged.Omit

open Reference MeasureTheory Filter Critical NonGaussian Stress
open Recovery.Letter Recovery.Letter.Restart.Symmetry
open Recovery.Layer.Band Recovery.Layer.Match
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Topology

variable {A : Type} [Fintype A] {q r n : ℕ} {ψ : RealTest}
    {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {ρ : Group3 →* Equiv.Perm A} {g : ↥(box n) → RealTest}

theorem site_zero (u : Space) : site u 0 = 0 := by
  have h := site_add u 0 0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem site_mul (u : Space) (b : ℕ) (i : Site) : site u (b • i) = b • site u i := by
  induction b with
  | zero => rw [zero_smul,zero_smul,site_zero]
  | succ b ih => rw [succ_nsmul,site_add,ih,succ_nsmul]

theorem kernel (h : Adapted f R ρ) (hψ : Invariant ψ) (hg : Arranged g)
    (e : Tag.Gain) (freq : ℝ) (m : ℕ) (z t : ℝ) (u : Group3) :
    let K := channel ψ f R e freq g m z t
    ∀ x i a, (K.rule (K.input (Layer.relabel (site u.1) (bits ρ u) x) i)).mass
      ((bits ρ u).symm a) = (K.rule (K.input x (site u.1 i))).mass a := by
  intro K x i a
  let a₀ := Classical.choice (Tag.channel e R freq 0).nonempty
  let w := pad (m := m) a₀ (K.input x (site u.1 i))
  let y := Layer.relabel (site u.1) (bits ρ u) x
  let w' := pad (m := m) a₀ (K.input y i)
  have hw (d : ↥(box m)) (hd : d.val ≠ 0) :
      w' d = (tagged (ρ u) u.2).symm (w (digit u.1 m d)) := by
    have hh : (digit u.1 m d).val ≠ 0 := by
      change site u.1 d.val ≠ 0
      exact fun hv => hd ((site u.1).injective (hv.trans (site_zero u.1).symm))
    unfold w w' pad
    rw [dite_eq_right hd,dite_eq_right hh]
    change (bits ρ u).symm (x (site u.1 (width m • i + d.val))) =
      (bits ρ u).symm (x (width m • site u.1 i + site u.1 d.val))
    rw [site_add,site_mul]
  have hs := signals ψ f g m z (u := u.1) (v := ρ u) (s := u.2)
    (p := row q r u.1) (q := digit u.1 n) (hψ u.1) (h.profile u.1) (hg u.1) w w' hw
  let F := Draw.signals m (Tag.mark (A := A)) z (Recovery.Letter.Restart.Mask.coefficient m (Tag.menu ψ f) g)
    (Stair.color _ Prod.snd)
  let T := Normalize.table ↥(box n) t (Tag.channel e R freq)
  change (T (F w')).mass ((bits ρ u).symm a) = (T (F w)).mass a
  dsimp only at hs
  unfold F
  rw [hs]
  exact normalize (h.tagged u e freq) (Signed.pair (digit u.1 n) u.2) t _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged.Omit
end
