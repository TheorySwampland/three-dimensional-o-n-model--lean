module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Lone.Probe

/-! The moving table and its duplicate suffice to identify the complete marked observation at every finite support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior

open Network Network.Flow Finset Acceleration Calibration
open Slot (Mass)
open Letter.Period.Magnetic.Report (vacuum zone)
open Network.Eliminate (low)
open Support (Space)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open Cluster (Scheme)
open Parent (Entries Length)
open Gap.Broad (Buffer Solution)
open Recovery.Letter (Word)
open Meet.Terminal (rule)
open scoped Classical

variable {κ A : Type} [Fintype A] [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} {Q : FieldLaw 2} {Δ p d σ u r H δ t C J α : ℝ}
    [FiniteDimensional ℝ (low Q Δ p)] {m n k j : ℕ}
    (X : High.Supply κ Q Δ p d u η)
    {gap : High.Supply.Gap σ Q Δ d} {v : Table.Map X.F.Tone}
    {s : High.Interpret.Stamp X.h X.m.a X.o v}
    (g : Scheme X.F u r H δ m n) (l : Length X.F u r δ)
    {U : A → Mass X.F u} {K : Reference.Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {b : Buffer X.F m u (Length.width X.F δ) t}
    (y : Solution b X.h (X.F.put X.o η.width v) U hc J C)
    (p₀ : Law A) (D : Entries A X.F (r*(1/2+δ)) r) (pad : A)
    (B : Bundle.Activity X.F u r) (q : ℝ)
    {M Y : Finset Site} {S : Finset (Finset Site)} {P : Site → Word A m → Law A}

local notation "x" => Bundle.duplicate X.F u r (X.arc k v) B
local notation "o₀" => X.F.put X.o η.width v
local notation "L" => (fun _ : Site => rule hc 0)
set_option maxHeartbeats 1400000

theorem physical (hs : X.Observed gap j v s) (hP : Controlled l y p₀ D M P)
    (hY : Y ⊆ M) (hf : Full m Y S) (c : Lag.Collar X.F u r (r*δ/10) n)
    (hw : (width m:ℝ) = X.F.ratio.val^(n+k))
    {O : Family} (hO : Separation X.F (r*(1/2+δ)) r Y O)
    (ht : 0 ≤ t) (ht' : t < 1/2)
    (hK : Carrier.Spin.Central m (Gap.Local.border m t) (rule hc))
    (hu : ∑ a, U a = vacuum X.F u η) (hx : Raise.Tracks g D x S q α) :
    ∃ T : Space X.F (r*(1/2+δ)) r Y →L[ℝ] ℝ, Reading η o₀ O T ∧
      ∀ a, T (step g l y p₀ D pad x M P q S Y a) =
      T (assembled g η (zone m t) pad P L l.edge l.small l.lattice D U M S Y a) := by
  have hi := Gap.invariant s hs.magnetic.similar
  obtain ⟨T,hT⟩ := realizes X.h (g.room.trans_lt g.small) hO hi
  exact ⟨T,hT,transfer g X.h l y p₀ D pad x q M P S hP hY hf c hw hT hO hi ht ht' hK hu hx
    (Parent.Lone.aligned X hs k B)⟩

theorem physical_at (hs : X.Observed gap j v s) (hP : Controlled l y p₀ D M P)
    (hY : Y ⊆ M) (hf : Full m Y S) (c : Lag.Collar X.F u r (r*δ/10) n)
    (hw : (width m:ℝ) = X.F.ratio.val^(n+k))
    {O : Family} {T : Space X.F (r*(1/2+δ)) r Y →L[ℝ] ℝ} (hT : Reading η o₀ O T)
    (hO : Separation X.F (r*(1/2+δ)) r Y O)
    (ht : 0 ≤ t) (ht' : t < 1/2)
    (hK : Carrier.Spin.Central m (Gap.Local.border m t) (rule hc))
    (hu : ∑ a, U a = vacuum X.F u η) (hx : Raise.Tracks g D x S q α) (a : ↥Y → A) :
    T (step g l y p₀ D pad x M P q S Y a) =
    T (assembled g η (zone m t) pad P L l.edge l.small l.lattice D U M S Y a) :=
  transfer g X.h l y p₀ D pad x q M P S hP hY hf c hw hT hO (Gap.invariant s hs.magnetic.similar)
    ht ht' hK hu hx (Parent.Lone.aligned X hs k B) a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior
end
