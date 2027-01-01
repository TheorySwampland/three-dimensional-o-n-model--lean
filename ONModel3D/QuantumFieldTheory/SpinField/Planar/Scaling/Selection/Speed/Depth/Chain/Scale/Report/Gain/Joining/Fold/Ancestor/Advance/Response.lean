module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Cut

/-! Restrict the outgoing posterior before applying a signed row on the original panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

namespace Advance

open Reference
open Recovery.Letter (Word)
open Update.Power (Pair)
open Reverse (Test)
open Marginal

variable {A : Type} [Fintype A] {s d n : ℕ}

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine le_combine)
open Meet.Taylor (kernel table response)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Marginal (energySeries energy_zero)
open Marginal.Grade (ray)

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel (width m) A} {p q : Letters A}
    (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)
    (hq : ∀ S x, 0 < entries q S x)

open Real (exp)
variable {M r k a : ℕ} {B D c : ℝ}

theorem cut_response (hr : 0 < r) (hB : 1 ≤ B) (hD : 0 < D) (hc' : 0 < c)
    {F : ℕ → Reverse.Row A s} (hf : ∀ j < k, Reverse.Cost q r a B (F j))
    (y : ℕ → Pair A s) (hn : n ≤ M) (hs : M ≤ s) (g : Word A n → Direction)
    (ht : ∀ j, M ≤ j → j < s → ∀ h : n ≤ j,
      Posterior.Envelope q k r (D*exp (-(2*c*j)))
        (Posterior.projection hc hp y (Nat.le_succ_of_le h) g -
          Posterior.crop (Nat.le_succ j) (Posterior.projection hc hp y h g))) :
    let L := weighted (Update.average hq s) F
    |coeff k (L (Posterior.projection hc hp y (le_refl s) (Posterior.crop (hn.trans hs) g))) -
      coeff k (L (Posterior.crop hs (Posterior.projection hc hp y hn g)))| ≤
      ((k:ℝ)+1)*(D*(B*(2^a*Reverse.mass a c*exp (-(c*M))))) :=
  cut_cost hq hr hB hD hc' le_rfl hf hn hs
    (fun _ h => Posterior.projection hc hp y h g) ht

end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
