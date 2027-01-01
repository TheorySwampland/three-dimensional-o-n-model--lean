module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Run

/-! Specify finite domains and the unmarked data actually needed up to a stopping level. -/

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


structure Domain (m : ℕ) (H : ℝ) (N : ℕ)
    (E : ℕ → Finset (Finset Site)) (M₀ : ℕ → Finset Site) : Prop where
  connected : ∀ i ≤ N, ∀ Y ∈ E i, Connected H Y
  inside : ∀ i < N, ∀ Y ∈ E (i+1), Y ⊆ M₀ i
  covers : ∀ i < N, ∀ Y ∈ E (i+1), Draw.Covers m H Y (E i)

structure Unmarked (η : Wide) (q : ℝ)
    (base : Source A F (r*(1/2+δ)) r H) (xs : ℕ → Bundle.Pair F u r)
    (N : ℕ) (T Z : ℝ) : Prop where
  one : 1 ≤ T
  start : Precision.Seed.Labelled A g.room H (q^2) (Real.log (q^2)) Z (xs 0).1 base
  slot : ∀ i ≤ N, ∀ j, ‖(xs i).2 j‖ ≤ T * ‖(xs i).1.1 j‖
  advance : ∀ i < N, ∀ Y S, Draw.Covers m H Y S → Y.Nonempty →
    Bundle.view F u r (q^2) Y (xs (i+1)).1 =
      ∑ e : ↥(Draw.choices m H S Y), Draw.selected g η q (xs i) e

theorem stage_tracks (hE : Domain m H N E M₀)
    (hb : Unmarked g η q base xs N T Z) {i : ℕ} (hi : i ≤ N) :
    Raise.Tracks g (stage g l y p pad cap q base xs E M₀ N i) (xs i) (E i) q T := by
  refine ⟨hb.one,?_,fun j _ => hb.slot i hi j⟩
  intro Y hY
  have hh := hE.connected i hi Y hY
  cases i with
  | zero =>
    rw [stage_zero,trim_at hY,seed_entry base hh]
    exact (hb.start.total Y hh).symm
  | succ i =>
    rw [stage_succ g l y p pad cap q base xs hi,trim_at hY,
      hb.advance i hi Y (E i) (hE.covers i hi Y hY) hh.1]
    exact step_sum g l y p _ pad (xs i) (M₀ i) _ (hE.covers i hi Y hY) q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
