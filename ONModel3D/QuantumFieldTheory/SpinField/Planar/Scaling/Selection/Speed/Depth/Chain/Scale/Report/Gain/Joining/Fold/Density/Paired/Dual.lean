module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Paired.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Paired.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Merge.Reading

/-! Use the same two predictions at the two oppositely oriented reference endpoints. No translated copy of the central observable is introduced. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Paired

open Critical Filter Finset Reference TreeJet WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Meet.Erase (inputs)
open Relay.Layout (Placed)
open Real (exp)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m j k s c g N R P d : ℕ} {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {w : List Signal.Mark} {mark : Fin 2 → A → ℝ} {z p : Site} {x : X}
    {hb : Baseline U s (-(j:ℤ))} {hc : Meet.Mixing.Interior K}
    {ε B H G : ℝ}

local notation "Y₀" => Survey.shell m g (Survey.thickness 4 j)
local notation "S₀" => Relay.Layout.domain m (c*j)
local notation "Q₀" => table hb (Relay.Layout.domain m (c*j)) x
local notation "T₀" => Survey.panel K Y₀ mark w
local notation "G₀" => Profile.test U s (-(j:ℤ)) (S := Survey.sites K Y₀ w)
local notation "D₀" => (TreeJet.Layout.outer m ((c*j)^N) R z : Set Site)
local notation "r₀" => Arm.test ε k j
local notation "e₀" => exp (-demand B G (P:ℝ)*j)

set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

open Lag.Puncture.Merge (Dual)
open Survey (axis)
open Relay.Positive (divisor)

theorem dual (ha : Input hc mark hb x c N k P ε B H G)
    (hH : 3 ≤ H) (hG : H ≤ G) (hB : 1 ≤ B)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hw : Expense.Record K g j w)
    (hs : Still.Restored K Y₀ mark w hb x k (budget m c) B ε (demand B G P))
    (i : Survey.Index w) (v : Site)
    (h : Placed m N (c*j) R (w.get i).1)
    (hR : R ≤ (w.get i).2.1)
    (ht : Survey.sites K Y₀ w ⊆ S₀)
    (hv : StatisticalMechanics.move ((w.get i).1+v) (box (j^2)) ⊆ S₀)
    (hplus : (w.get i).1 + axis (w.get i).2.1 ∈ S₀)
    (hminus : (w.get i).1 - axis (w.get i).2.1 ∈ S₀)
    (hl : ∀ a ∈ (T₀).legs.erase i,
      (↑(inputs K ((Y₀) (w.get a)).2 ((Y₀) (w.get a)).1) : Set Site) ⊆
      (↑(TreeJet.Layout.outer m ((c*j)^N) R (w.get i).1) : Set Site)ᶜ)
    (V : X → X → (↥(box (j^2)) → A) → Direction) (y : X) (τ : ℝ)
    (f g' : Entry.Output A (TreeJet.Layout.report m ((c*j)^N) R (w.get i).1) → Direction) :
    let u := divisor mark U s (-(j:ℤ)) x (w.get i).2.1
    let M := Lag.Puncture.Axial.point mark u (w.get i).2.2
      (⟨(w.get i).1,ht (Survey.included K Y₀ w i (by simp [Survey.support]))⟩ : ↥S₀)
    let Z := Relay.center Q₀ ((Relay.Truncate.cut k (exp (τ*j)) ∘ V x y) ∘ crop hv)
    let D := (TreeJet.Layout.outer m ((c*j)^N) R (w.get i).1 : Set Site)
    Prediction Q₀ k r₀ D (h.sample hc) (M*Z) f (exp (G*j)) e₀ →
    Prediction Q₀ k r₀ D (h.sample hc) M g' (exp (G*j)) e₀ →
    Dual hb mark V x y i v k τ ε B (total B G) P (Wedge.area Q₀ (h.sample hc) k r₀ f g')
      ht hv hplus hminus := by
  intro u M Z D hf hg
  obtain ⟨a,b,_⟩ := Outward.either hw ha.room ha.mult i
  have hp : (w.get i).1 ∈ S₀ := ht (Survey.included K Y₀ w i (by simp [Survey.support]))
  let J := footprint j (w.get i).1 ((w.get i).1+v)
  have hj : J ⊆ S₀ := Finset.insert_subset hp hv
  have hm : TreeJet.Local ↑J M :=
    local_point hp (Exchange.Lift.read mark u (w.get i).2.2) _ _
  have hz : TreeJet.Local ↑J (M*Z) :=
    local_charge (Q := Q₀) hv (Relay.Truncate.cut k (exp (τ*j)) ∘ V x y) hm
  have hn : 0 ≤ G := by linarith
  constructor
  · exact compare h a (w.get i).2.2 (ha.point _ _ a) hG hn ha.depth ha.stable
      hw ht _ hl hB he he' hs hj (footprint_bound hw.large _ _) hz hm
      (by rw [add_sub_cancel_left,Magnet.norm_axis]) hR f g' hf hg
  exact compare h b (w.get i).2.2 (ha.point _ _ b) hG hn ha.depth ha.stable
    hw ht _ hl hB he he' hs hj (footprint_bound hw.large _ _) hz hm
    (by rw [sub_right_comm,sub_self,zero_sub,norm_neg,Magnet.norm_axis]) hR f g' hf hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Paired
end
