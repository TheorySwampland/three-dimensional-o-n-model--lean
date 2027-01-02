module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Translate

/-! Translate the tag after reporting a point. If neither small ball contains it, the occupied set stays unchanged in both charts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address

open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Start
open Finset
open scoped NNReal Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {a₀ θ : Wide}
    {r u K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c a₀ o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {v : ℝ → Fin d → ℝ}
    {b t : ℝ} {M : Rates} {m₁ : ℝ}

variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    (A : Seam.Full e s hK hc v u r M m₁ 0)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val)

variable {X V Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
set_option maxHeartbeats 800000
open Filter
open scoped Topology
open Acceleration
open Acceleration.Support (slide)
open Network.Flow.Mark.Tree (nodes mem_nodes)
open Scaling.Selection.Letter.Period.Magnetic.Placement (translate_price)
open Scaling.Selection.Letter.Period.Magnetic
open Stress.Fixed.Construction.Mesh.Root (embed)
open Precision.Seed (relabel transmit)
variable {ι₀ : Type*} {l : Filter ι₀} [l.NeBot] {p : ι₀ → ℝ} {H : ℝ}
    (hp : Tendsto p l (𝓝[≠] 0)) {δ : ℝ}

variable {z : Site} {i : Item} (hz : Register.shift z X = Y)
    (hf : Fit F) (hr : 0 < r) (hδ : u+δ ≤ r) (w : Fiber F u r X)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem fits_shift (F : Frame κ) (v r : ℝ) (z k : Site) (i : Item) :
    fits F v r (z+k) (Placement.shift (r • embed z) i) ↔ fits F v r k i := by
  rw [fits,fits,Placement.center_shift,Placement.last_shift,map_add,smul_add,
    add_comm (r • embed z),add_sub_add_right_eq_sub]

include hz hf hr hδ in
omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem report_shift (hi : i ∈ nodes w.val) :
    let k := report F u δ r X i
    let k' := report F u δ r Y (Placement.shift (r • embed z) i)
    k' = z+k ∨ k' ∉ Y ∧ k ∉ X := by
  let y := Contact.cell F u r X i
  let y' := Contact.cell F u r Y (Placement.shift (r • embed z) i)
  have hi' : Placement.shift (r • embed z) i ∈ nodes (slide hz w).val := by
    obtain ⟨m,rfl⟩ := mem_nodes.mp hi
    exact mem_nodes.mpr ⟨m,rfl⟩
  by_cases hh : fits F δ r y i
  · left
    rw [hit hf hr hδ w.property hi hh]
    exact hit hf hr hδ (slide hz w).property hi' ((fits_shift F δ r z y i).mpr hh)
  have hk : ¬fits F δ r y' (Placement.shift (r • embed z) i) := by
    intro hk
    have ht := unique_site hf hr hδ ((fits_shift F u r z y i).mpr (cell w.property hi).2) hk
    exact hh ((fits_shift F δ r z y i).mp (ht.symm ▸ hk))
  right
  exact ⟨by rw [report,ite_eq_right hk]; exact skipped_out _,
    by rw [report,ite_eq_right hh]; exact skipped_out _⟩

include hf hr hδ in
omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem track_shift (hi : i ∈ nodes w.val) (S : Finset Site) (p : Fiber F u r X) :
    relabel hz (Bare.track S (report F u δ r X i,p)) =
    Bare.track (Register.shift z S) (report F u δ r Y (Placement.shift (r • embed z) i),slide hz p) := by
  rcases report_shift hz hf hr hδ w hi with hh|⟨hh,hh'⟩
  · rw [hh]
    exact (Bare.track_slide hz S _).symm
  simp only [relabel,Bare.track,ite_eq_right hh,ite_eq_right hh']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end
