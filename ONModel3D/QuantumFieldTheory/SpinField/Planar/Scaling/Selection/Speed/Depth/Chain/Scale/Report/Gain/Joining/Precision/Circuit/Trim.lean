module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Capacity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Correction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Labelled

/-! Restrict the full-plane activity to a genuine finite family without introducing unsupported singleton inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Network Network.Flow Acceleration Calibration
open Slot (Mass Room)
open Letter.Period.Magnetic.Report (zone)
open Cluster (Scheme)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Gap.Broad (Buffer Solution)
open Meet.Terminal (rule)
open Recovery.Letter (Word)
open Parent (Entries Length)
open Turn
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r H δ γ t C J q R Z K₁ T : ℝ}
    {η : Wide} {m a : ℕ} (g : Scheme F u r H δ m a) (l : Length F u r δ)
    {h : Room F u η γ} {o : F.Tables} {U : A → Mass F u}
    {K : Reference.Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {b : Buffer F m u (Length.width F δ) t} (y : Solution b h o U hc J C)
    (p : Law A) (d : Entries A F (r*(1/2+δ)) r) (pad : A) (x : Bundle.Pair F u r)
    (M : Finset Site) (P : Site → Word A m → Law A) {S S' : Finset (Finset Site)}

open Precision.Count (Connected)
open Acceleration.Support (Space)
open Filter
open scoped Topology

variable {ι : Type} {f : Filter ι} {G ε : ℝ} (cap : Experiment.Capacity hc J ε G)
    {N : ℕ} {Y : Finset Site} {M₀ : ℕ → Finset Site} {E : ℕ → Finset (Finset Site)}

abbrev Source (A : Type) (F : Frame κ) (v r H : ℝ) :=
  ∀ X, Connected H X → Activity A (Space F v r X) X

def seed (c : Source A F u r H) : Entries A F u r :=
  fun X => if h : Connected H X then c X h else 0

def trim (S : Finset (Finset Site)) (d : Entries A F u r) : Entries A F u r :=
  fun X => if X ∈ S then d X else 0

variable {e : Entries A F u r}

omit [Fintype A] in
theorem trim_at (hY : Y ∈ S) : trim S e Y = e Y := ite_eq_left hY

omit [Fintype A] in
theorem trim_outside (hY : Y ∉ S) : trim S e Y = 0 := ite_eq_right hY

theorem trim_on (h : Fast.On q S e Z) : Fast.On q S (trim S e) Z :=
  fun X hX => by rw [trim_at hX]; exact h X hX

omit [Fintype A] in
theorem seed_entry (c : Source A F u r H) (hY : Connected H Y) :
    seed c Y = c Y hY := dite_eq_left hY

theorem seed_on {c : Source A F (r*(1/2+δ)) r H} {B : Bundle.Activity F u r}
    (hc : Precision.Seed.Labelled A g.room H (q^2) (Real.log (q^2)) Z B c)
    (hq : 0 < q) (hs : ∀ X ∈ S, Connected H X) : Fast.On q S (trim S (seed c)) Z := by
  intro Y hY
  rw [trim_at hY,seed_entry c (hs Y hY),← Fast.exponential hq]
  exact hc.price Y (hs Y hY)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
