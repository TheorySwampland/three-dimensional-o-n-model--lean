module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Panel.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Primitive


/-! Extend the local comparison to every center. Coarse sites beyond the inner half contribute only exterior functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Panel

open Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Update (Layers)
open Meet.Taylor (table)
open Real (exp)
open scoped Classical

variable {A I : Type} {m N n s r d k : ℕ} {u : Site} {M D B c δ : ℝ}

open Meet.Reading (Hilbert positive)
open Tier (lo)
open Update.Ring (Step)
open Strip (includeTest halfway)
open StatisticalMechanics (move)
open PowerSeries (coeff logOf)

variable {ε : ℝ}

open Node (tick tick_mem)
open Recovery.Layer.Band.Tree (extract)

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {z : Letters A} (hz : ∀ S x, 0 < entries z S x) {X Z : Hilbert z}

theorem material (hk : 2 ≤ k) (hd : 0 < δ) (h : Decays z k δ D (canon hz X))
    (he : Source.Bound z k δ ε (X-Z)) (hr : r ≤ s) :
    Moment (table z hz (box s)) k (D*exp (-(δ*r)) + D*exp (-(δ*r)) + ε)
      ((partialWord (canon hz X) r ∘ extract hr) - partialWord (canon hz Z) s) := by
  refine NormLE.word ?_ (by omega) hz
  rw [← (Hilbert.tests z).expand_sub (box s) _ _,partial_expand,canon_sum]
  change NormLE z k _ ((Hilbert.tests z).expand (box s)
    (partialWord (canon hz X) r ∘ Meet.Reading.project (Critical.Cut.box_subset hr)) - _)
  rw [← (Hilbert.tests z).expand_refine (Critical.Cut.box_subset hr),partial_expand,canon_sum]
  exact gap hz hk hd h he hr

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem exterior_tick (H : Layers A) (hu : u ∉ box (N/2)) :
    Away (fun x => tick H N x u) := by
  intro x y he
  unfold tick
  split
  · rename_i hv
    refine congrArg (partialWord H (N/16)) (funext fun i =>
      he (atSite (energy_support le_rfl hv) i) ?_)
    intro hi
    have h : u+i.val ∈ box (N/4) := hi
    exact hu (by
      simpa only [add_neg_cancel_right] using add_inside h (neg_inside i.property)
        (by omega : N/4+N/16 ≤ N/2))
  rfl

theorem periphery (hh : Homogeneous z)
    (hk : 2 ≤ k) (hd : 0 < δ) (h : Decays z k δ D (canon hz X))
    (he : Source.Bound z k δ ε (X-Z))
    (hr : N/16 ≤ s) (hs : 8*s ≤ N) (u : Site) :
    Discard (table z hz (box N)) k
      (D*exp (-(δ*↑(N/16:ℕ))) + D*exp (-(δ*↑(N/16:ℕ))) + ε)
      ((fun x => tick (canon hz X) N x u) - includeTest A s N u (partialWord (canon hz Z) s)) := by
  change Discard _ _ _ ((fun x => tick (canon hz X) N x u) - halfway s u _)
  by_cases hu : u ∈ box (N/2)
  · have h₀ := move_inside hu (by omega : N/2+s ≤ N)
    rw [Strip.halfway_eq hu h₀]
    refine Discard.of_moment ?_
    have hv := Critical.Cut.box_subset (by omega : N/2 ≤ 3*N/4) hu
    simp only [tick_mem _ _ hv]
    exact ((table_crop hz hh h₀).moment _).mpr (material hz hk hd h he hr)
  rw [Strip.halfway_zero hu,sub_zero]
  exact Discard.of_away (exterior_tick _ hu) (material hz hk hd h he hr).nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Panel
end
