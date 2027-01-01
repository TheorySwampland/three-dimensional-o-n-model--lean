module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.DirectionAt

/-! The row of degree l on a retained set can be formed without any ambient word completion. It depends only on the prices at the selected sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow MeasureTheory
open scoped Classical Topology
open Scaling.Selection.Letter.Period.Magnetic (N)
open Route.Trace (State Kernels record tracked measurable_tracked)
open Shield.Zoom (Columns)
open Translation (Tilt)

variable {κ : Type} {F : Frame κ} {η θ a : Wide} {u r C : ℝ}
    {A Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    (T : Tilt A) (b₀ : Columns A F u r θ) (I : Type) (z : Z)
    {X U V Y : Finset Site} {t : ℝ} {l : ℕ}

def localAtoms (X : Finset Site) (v : Site → A → ℝ) (U : Finset Site) (l : ℕ) :
    N (State I Z F u r X) :=
  ∑ Y ∈ (U ∩ X).powersetCard l, ∑ w, wordCharge v Y w • b₀.source I z X Y w

theorem atoms_local (hu : U ⊆ T.zone) (t : ℝ) (l : ℕ) :
    atoms T 1 U (spread T (b₀.source I z T.zone)) t l =
      localAtoms b₀ I z T.zone (wordSlope T t) U l := by
  rw [atoms,localAtoms,inter_eq_left.mpr hu]
  refine sum_congr rfl fun Y hy => ?_
  rw [spread_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [fill_charge T ((mem_powersetCard.mp hy).1.trans hu)]

omit [MeasurableSpace A] [Nonempty A] in
theorem localAtoms_congr {v v' : Site → A → ℝ} (h : ∀ i ∈ U ∩ X, ∀ w, v i w = v' i w) :
    localAtoms b₀ I z X v U l = localAtoms b₀ I z X v' U l := by
  refine sum_congr rfl fun Y hy => sum_congr rfl fun w _ => ?_
  exact congrArg (· • b₀.source I z X Y w) (prod_congr rfl fun i _ =>
    h i.val ((mem_powersetCard.mp hy).1 i.property) (w i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
