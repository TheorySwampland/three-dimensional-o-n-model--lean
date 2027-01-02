module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occupancy.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Bare

/-! The assigned insertion region identifies exactly the new pin, if any. The remaining test vanishes on every output allowed by the local kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Precision.Seed (Bare Mark valid)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start.Local (site region)
open Acceleration.Start.Transfer
open Translation.Reversal.Monomial (unassigned)
open scoped Classical NNReal

variable {κ Z : Type} {F : Frame κ} {T : Tuning κ}
    {V Y X : Finset Site} {S R : Finset ↥V} {i : ↥V}
    {B C K u r b t : ℝ} {η θ a : Wide} {s : ℝ≥0}
    {D : Bare F u r X η θ B} {D' : Bare F u r X η θ C}

set_option maxHeartbeats 900000

variable {A : Kernel} {E : Set (Flow.Family × Network.Volume.Space)}

def Records (r : ℝ) (S R : Finset ↥V) (E : Set (Flow.Family × Network.Volume.Space)) :=
  ∀ w y, (w,y) ∈ E → ∀ i : ↥V, i.val = site r y ∨ i ∈ S ↔ i ∈ R

theorem untouched (r : ℝ) (S : Finset ↥V) :
    Records r S S ((Cell.choose r V).cell S none) := by
  intro w y hy i
  refine ⟨fun h => h.elim (fun he => ?_) id, Or.inr⟩
  by_contra hn
  have hh := (Cell.choose_iff (r := r) S w y i).mpr ⟨he.symm,hn⟩
  have h₀ : (Cell.choose r V).pick S (w,y) = none := hy
  rw [h₀] at hh
  contradiction

theorem touched (r : ℝ) (S : Finset ↥V) (i : ↥V) :
    Records r S (insert i S) ((Cell.choose r V).cell S (some i)) := by
  intro w y hy k
  rw [((Cell.choose_iff (r := r) S w y i).mp hy).1,mem_insert]
  exact or_congr Subtype.val_inj Iff.rfl

theorem volume (hb : Bulk.Size F u r b) (hE : MeasurableSet E)
    (he : Records r S R E) (ha : Band.Law F T u r b η θ A)
    (a : Wide) (w : Mark F u r X) (hw : Fits S w) (f : Table.Map (Mark F u r X))
    (hf : ∀ y, Fits R y → f y = 0) :
    N.eval _ (Bulk.run ha.normal hb T (Shell.adjust η a) hE w.2)
      (N.pre (Bare.track w.1) (Bare.measurable_track w.1) f) = 0 := by
  rw [Bulk.eval]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem (μ := MeasureTheory.volume)
    (Acceleration.Start.Local.region_measurable r X)] with y hy
  by_cases h : (w.2.val,y) ∈ Bulk.domain F T ∩ E
  · have hx : site r y ∈ X := hy
    let g := N.pre (Bare.track w.1) (Bare.measurable_track w.1) f
    refine mul_eq_zero_of_right _ (ha.vanish hw.1.2 h.1 (Shell.adjust_le η a)
      (Shell.test g (site r y)) ?_)
    intro q hq
    have hs := insert_subset hx hw.1.1
    rw [Shell.test_eq g _ (hq.enlarge le_rfl hs)]
    unfold g
    rw [N.pre_apply,Bare.track,ite_eq_left hx]
    refine hf _ ⟨⟨hs,hq⟩,fun i => ?_⟩
    change i.val ∈ insert (site r y) w.1 ↔ i ∈ R
    rw [mem_insert,hw.2]
    exact he _ _ h.2 i
  rw [Bulk.weight,Set.indicator_of_notMem h,zero_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy
end
