module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Install

/-! Iterate the actual full-plane transformation along one unmarked trajectory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed

open Network Network.Flow Acceleration
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Slot (Mass Room)
open Gap.Broad (Buffer Solution)
open Gap.Broad.Exchange (Selected)
open Meet.Terminal (rule)
open Symmetry (Fixed move move_based letter_apply)
open Symmetry.Cube (action)

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r H δ γ t C J q : ℝ}
    {η : Wide} {m n : ℕ} {β : Group3 →* Equiv.Perm A}
    (l : Length F u r δ) {h : Room F u η γ} {o : F.Tables} {U : A → Mass F u}
    {K : Reference.Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {b : Buffer F m u (Length.width F δ) t} {y : Solution b h o U hc J C}
    {p : Law A} {d : Entries A F (r*(1/2+δ)) r}
    {P : Site → Word A m → Law A}

theorem process (s : Cluster.Scheme F u r H δ m n) (pad : A)
    (hv : Symmetry.Spatial.Strong β η U) (hp : ∀ k a, p.mass (β k a) = p.mass a)
    (hy : Selected β y) (ht : 0 ≤ t) (ht' : t < 1/2)
    (hr : Carrier.Spin.Central m (Gap.Local.border m t) (rule hc))
    (hc' : Carrier.Tier.Respects β K)
    (v : ℕ → Entries A F (r*(1/2+δ)) r) (x : ℕ → Bundle.Pair F u r)
    (P : ℕ → Site → Word A m → Law A) (hx : ∀ j, Affine.Background η q (x j))
    (h₀ : Affine.Uniform β η (v 0))
    (he : ∀ j i w a, (P j i w).mass a =
      (rule hc 0 w).mass a + y.edit.change p (inputs l h m (v j) i) w a)
    (hs : ∀ j, v (j+1) = Precision.Circuit.plane s l y p (v j) pad (x j) (P j) q) :
    ∀ j, Affine.Uniform β η (v j) := by
  intro j
  induction j with
  | zero => exact h₀
  | succ j ih =>
    rw [hs]
    exact Affine.plane l s ih hv hp pad (hx j) hy ht ht' hr hc' (he j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed
end
