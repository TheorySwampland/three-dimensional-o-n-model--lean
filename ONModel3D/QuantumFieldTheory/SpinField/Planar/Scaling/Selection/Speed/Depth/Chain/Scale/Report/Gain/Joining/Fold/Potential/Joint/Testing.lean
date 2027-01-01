module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Ticket

/-! Combine the actual reverse readings and the common posterior bound with the centered ticket. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical
open UniqueCFT.Report (Law)
open Reference
open Meet.Taylor (table)
open Meet.Terminal (support)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine le_combine)
open Update.Ring (combine_mono)
open Recovery.Letter (Word)
open Reverse (Test lift)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Posterior (channel tableAt background crop)

open Posterior (Clip projection)

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m n N k t r a s : ℕ} {K : Channel (width m) A}
    {p q : Letters A} (hc : Meet.Mixing.Interior K)
    (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    {E B D C δ : ℝ} {y : ℕ → Update.Power.Pair A s} {H : ℕ → Update.Layers A}
    {F T : ℕ → Reverse.Row A s}

local notation "μ" => tableAt (m := m) hp N
local notation "ν" => table q hq (box N)
local notation "read₀" => Advance.weighted (Update.average hp s) F
local notation "read₁" => Advance.weighted (Update.average hq s) T
local notation "halfN" => Nat.div_le_self N 2
local notation "baseN" => le_combine N m

theorem Measures.mono {I : Type} [Fintype I] {u : Law I} {U : I → Direction}
    (h : Measures u k r B U) (hC : B ≤ C) : Measures u k r C U :=
  fun {_ _} hg => (h hg).trans (mul_le_mul_of_nonneg_right hC hg.1)

set_option maxHeartbeats 1250000 in
theorem testing (hN : combine N m ≤ s) (hn : combine n m ≤ N/2)
    (ha : 0 < a) (ht : 0 < t)
    (hD : 1 ≤ ((k:ℝ)+1)*D) (he : 2*(((k:ℝ)+1)*D)*δ ≤ E)
    (h₀ : Measures μ k r C (rows hp F hN))
    (h₁ : Measures ν k r C (rows hq T ((baseN).trans hN)))
    (h : Marginal.Sheet.Ready hc hp hq (fun i => (y i).1) H (Shift.outer N) k r E C)
    (hT : ∀ d ≤ k, Coordinate.Center.Ticket q hq N
      (fun u => read₁ (crop ((baseN).trans hN) u)) H d t δ)
    (hR : ∀ d ≤ k, ∀ g : Word A (combine n m) → Direction, Posterior.Envelope p k a B g →
      |coeff d (read₀ (crop (hn.trans ((halfN).trans ((baseN).trans hN))) g)) -
        coeff d (read₁ (crop ((baseN).trans hN) (projection hc hp y (hn.trans halfN) g)))| ≤ E)
    (hC : ∀ g : Word A (combine n m) → Direction, Posterior.Envelope p k a B g →
      Clip q k (max (2*(2*r)) t) D E halfN (projection hc hp y (hn.trans halfN) g)) :
    Testing hc hp hq y H (rows hp F hN) (rows hq T ((baseN).trans hN))
      (hn.trans halfN) halfN (N/4) k t r a B D C E := by
  refine ⟨?_,ticket hq ((baseN).trans hN) le_rfl ht hD hT he,?_,h₀,h₁,h⟩
  · intro d hd g hg
    rw [rows_read,rows_read]
    exact hR d hd g hg
  exact Posterior.pair hc hp hq y hn halfN (by omega) ha hC

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
