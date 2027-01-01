module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Trim

/-! Build the positive channel and prove it uses the exact correction throughout the admissible range. -/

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

def corrected (z : Site) : Word A m → Law A :=
  if hs : ∀ i, Activity.size (Parent.inputs l h m d z i) ≤ ε then
    Experiment.correction (cap.safe y.edit y.fee) cap.positive.le le_rfl p
      (Parent.inputs l h m d z) hs
  else rule hc 0

def Safe (l : Length F u r δ) (h : Room F u η γ) (m : ℕ) (ε : ℝ)
    (d : Entries A F (r*(1/2+δ)) r) : Prop :=
  ∀ z i, Activity.size (Parent.inputs l h m d z i) ≤ ε

theorem safe_of_on (hs : Fast.On q S d Z) (hz : 0 ≤ Z)
    (ho : ∀ z, {z} ∉ S → d {z} = 0) (he : l.up.cost η * Z ≤ ε) :
    Safe l h m ε d :=
  fun z i => (Parent.input_bound l h d z hs hz ho i).trans he

theorem guard_eq (hs : Safe l h m ε d) (z : Site) :
    corrected l y p d cap z =
      Experiment.correction (cap.safe y.edit y.fee) cap.positive.le le_rfl p
        (Parent.inputs l h m d z) (hs z) := dite_eq_left (hs z)

theorem guard_mass (hs : Safe l h m ε d) (z : Site) (w : Word A m) (a : A) :
    (corrected l y p d cap z w).mass a =
      (rule hc 0 w).mass a + y.edit.change p (Parent.inputs l h m d z) w a := by
  rw [guard_eq l y p d cap hs]
  rfl

theorem guard_controlled (hs : Safe l h m ε d) : Controlled l y p d M (corrected l y p d cap) :=
  fun z _ => guard_mass l y p d cap hs z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
