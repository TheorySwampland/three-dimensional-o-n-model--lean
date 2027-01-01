module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Total.Single


/-! The complete narrow word recursion has exactly unit mass, before quotienting. Marginalizing every output letter replaces its children by vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Level

open Network Network.Flow Finset
open Flow.Slot (Mass)
open Placement (Layout)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Report (Step)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
open Restart.Symmetry (Signed)
open Restart.Symmetry (Group3 site)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Network.Flow.Frame κ} {q u v s Δ σ : ℝ} {m k n : ℕ}
    {S : Step F u Δ σ m A Θ} {K : Reference.Channel (width m) A}
    {ρ : Group3 →* Equiv.Perm A}

open Report (vacuum)
open Critical (Spacing)
open UniqueCFT.Rigidity.Arc (Jet)

variable {p : A → (Fin k → A) → ℝ} (hp : Rows ρ p)
    (η : Wide) (hA : 1 ≤ F.protect) (hq : q < 1/2) (hu : u < 1/2)
    (Y : A → Mass F q)

include hp in
theorem total {E : Type} [AddCommGroup E] [Module ℝ E] (x : (Fin k → A) → E) :
    (∑ c, ∑ t, p c t • x t) = ∑ t, x t := by
  rw [sum_comm]
  exact Finset.sum_congr rfl fun t _ => by rw [← Finset.sum_smul,hp.total,one_smul]

include hp in
theorem mass (T : Layout F q u k) (hy : ∑ c, Y c = vacuum F q η) :
    (∑ c, ∑ t, p c t • T.product η hA hq (fun i => Y (t i))) = vacuum F u η := by
  rw [total hp,← Total.product_zero T η hA hq,← hy]
  rw [ContinuousMultilinearMap.map_sum]

theorem raw_mass (hf : S.weights.Realizes K S.mark S.r)
    (hc : Letter.Packet.Field.Symmetry.Compatible ρ K)
    [Nonempty A] {X : A → Mass F u} (hx : ∑ c, X c = vacuum F u S.η) (j : ℕ) :
    ∑ c, raw S K X j c = vacuum F u S.η := by
  induction j with
  | zero => exact hx
  | succ j ih => exact mass (rows hf hc) S.η S.protect S.region.small _ (Full.layout S) ih

variable {b : ℝ} (hqu : q ≤ u) (hr : Report.Region S.grading u q S.r b)

theorem track_mass (hf : S.weights.Realizes K S.mark S.r)
    (hc : Letter.Packet.Field.Symmetry.Compatible ρ K)
    [Nonempty A] {X : A → Mass F q} (hx : ∑ c, X c = vacuum F q S.η) (j : ℕ) :
    ∑ c, track S K hqu hr X j c = vacuum F q S.η := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    refine mass (rows hf hc) S.η S.protect S.region.small
      (widen hqu S.η ∘ track S K hqu hr X j) (narrow S hr) ?_
    simp only [Function.comp_apply,← map_sum,ih]
    exact reprice_vacuum hqu (le_refl S.η.val)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Level
end
