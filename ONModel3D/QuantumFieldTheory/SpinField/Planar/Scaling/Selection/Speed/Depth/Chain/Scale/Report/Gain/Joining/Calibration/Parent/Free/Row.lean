module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Physical.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Physical.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Direct

/-! Read each sparse Fourier symbol on the full parent block. The unused coordinates have their exact vacuum sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free

open Finset Network Network.Flow
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Slot (Mass Room point)
open Letter.Period.Magnetic
open Report (Step Active Mode vacuum zone)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Symmetry.Cube (probe)
open Meet.Terminal (rule)
open Gap.Physical (Block)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ}
    {u Δ σ γ t : ℝ} {m : ℕ} {η : Wide}
    (S : Step F u Δ σ m A Θ) (b : Block F m u t)
    (Y : A → Mass F u) (pad : A)
    {K : Reference.Channel (width m) A} (hc : Meet.Mixing.Interior K)
    {ρ : Group3 →* Equiv.Perm A}

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable (s : Active m S.r) (ht : S.r ≤ t) {hA : 1 ≤ F.protect}
    {L : Mass F u →L[ℝ] ℝ}
    (hL : Initial.Tested L) (hp : Gap.Fan.Permutes η L)

local notation "P" => Initial.Step.layout S s
local notation "f" => Gap.Physical.Block.lift S s ht

include hL hp in
theorem inserted :
    Gap.Array.Insert (b.test η hA L) (vacuum F u η) f
      (L ∘ (P).product η hA b.small) := by
  refine b.insert hL hp (Gap.Physical.Block.lift_injective S s ht)
    (Gap.Physical.pulls P hL) (fun x => ?_)
  refine ⟨(P).assemble x,congrArg L ((P).product_point η hA b.small x),?_⟩
  intro z
  exact Gap.Physical.located_iff P x z

include ht hL hp in
theorem symbol_sum (hY : ∑ a, Y a = vacuum F u η) (j : Fin s.val.card → Mode A) :
    ∑ w, Gap.Array.extend (zone m t) pad (Gap.Array.row (b.test η hA L) (fun _ => Y)) w *
      Gap.symbol S.mark s.val j w =
    L ((P).product η hA b.small (fun i => Initial.Step.raw S.mark Y (j i))) := by
  rw [Gap.Array.sum_extend]
  have he (w : ↥(zone m t) → A) (i : Fin s.val.card) :
      Gap.Array.pad (zone m t) pad w (Report.site s.val i) = w (f i) := dite_eq_left (f i).property
  have hR := Gap.Array.Insert.read (A := A) (U := fun _ => Y)
    (inserted S b s ht (hA := hA) hL hp) (Gap.Physical.Block.lift_injective S s ht)
    (fun _ _ => hY) (fun i a => Report.read S.mark a (j i))
  simp only [Gap.symbol,he]
  convert hR using 2
  · ext
    simp
  simp only [Function.comp_apply,Initial.Step.raw,Gap.Array.mix]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free
end
