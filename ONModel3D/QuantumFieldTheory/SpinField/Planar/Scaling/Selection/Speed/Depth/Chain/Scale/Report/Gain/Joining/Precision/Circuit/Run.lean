module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Plane

/-! Use the same positive correction for the full-plane evolution and every finite prefix. -/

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

variable (q : ℝ) (base : Source A F (r*(1/2+δ)) r H)
    (xs : ℕ → Bundle.Pair F u r)
    (v : ℕ → Entries A F (r*(1/2+δ)) r)


def stage (E : ℕ → Finset (Finset Site)) (M₀ : ℕ → Finset Site) (N : ℕ) :
    ℕ → Entries A F (r*(1/2+δ)) r
  | 0 => trim (E 0) (seed base)
  | i+1 =>
    if i < N then
      let old := stage E M₀ N i
      trim (E (i+1)) (step g l y p old pad (xs i) (M₀ i) (corrected l y p old cap) q (E i))
    else 0

def field : ℕ → Entries A F (r*(1/2+δ)) r
  | 0 => seed base
  | i+1 =>
    let old := field i
    plane g l y p old pad (xs i) (corrected l y p old cap) q

theorem stage_zero (E : ℕ → Finset (Finset Site)) (M₀ : ℕ → Finset Site) (N : ℕ) :
    stage g l y p pad cap q base xs E M₀ N 0 = trim (E 0) (seed base) := rfl

theorem stage_succ {i : ℕ} (hi : i < N) :
    let old := stage g l y p pad cap q base xs E M₀ N i
    stage g l y p pad cap q base xs E M₀ N (i+1) =
      trim (E (i+1)) (step g l y p old pad (xs i) (M₀ i) (corrected l y p old cap) q (E i)) := by
  dsimp only
  rw [stage,ite_eq_left hi]

theorem stage_off (i : ℕ) (hY : Y ∉ E i) :
    stage g l y p pad cap q base xs E M₀ N i Y = 0 := by
  cases i with
  | zero => exact trim_outside hY
  | succ i =>
    rw [stage]
    split
    · exact trim_outside hY
    rfl

theorem stage_stop {i : ℕ} (hi : N < i) :
    stage g l y p pad cap q base xs E M₀ N i = 0 := by
  obtain _ | i := i
  · omega
  rw [stage,ite_eq_right (by omega : ¬ i < N)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
