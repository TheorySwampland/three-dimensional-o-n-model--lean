module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Edge

/-! Use only the price and the actual first-layer sum on admissible supports of a finite trial. -/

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

structure StartAt (q Z : ℝ) (D : Finset (Finset Site)) (x : Bundle.Activity F u r)
    (base : Source A F (r*(1/2+δ)) r H) : Prop where
  total : ∀ X ∈ D, ∀ hx, Bundle.view F u r (q^2) X x =
    Bundle.extend F r g.room X (∑ c, base X hx c)
  price : ∀ X ∈ D, ∀ hx, Activity.size (base X hx) * Real.exp (Real.log (q^2) * (X.card-1 : ℕ)) ≤ Z

structure FiniteRows (η : Wide) (q : ℝ)
    (base : Source A F (r*(1/2+δ)) r H) (xs : ℕ → Bundle.Pair F u r)
    (E : ℕ → Finset (Finset Site)) (M₀ : ℕ → Finset Site)
    (N : ℕ) (T Z : ℝ) : Prop where
  connected : ∀ i ≤ N, ∀ Y ∈ E i, Connected H Y
  inside : ∀ i < N, ∀ Y ∈ E (i+1), Y ⊆ M₀ i
  full : ∀ i < N, ∀ Y ∈ E (i+1), Full m Y (E i)
  one : 1 ≤ T
  start : StartAt g q Z (E 0) (xs 0).1 base
  slot : ∀ i ≤ N, ∀ j, ‖(xs i).2 j‖ ≤ T * ‖(xs i).1.1 j‖
  advance : ∀ i < N, ∀ Y ∈ E (i+1),
    Bundle.view F u r (q^2) Y (xs (i+1)).1 =
      ∑ e : ↥(Draw.choices m H (E i) Y), Draw.selected g η q (xs i) e

theorem finite_tracks (hb : FiniteRows g η q base xs E M₀ N T Z) {i : ℕ} (hi : i ≤ N) :
    Raise.Tracks g (stage g l y p pad cap q base xs E M₀ N i) (xs i) (E i) q T := by
  refine ⟨hb.one,?_,fun j _ => hb.slot i hi j⟩
  intro Y hY
  have hh := hb.connected i hi Y hY
  cases i with
  | zero =>
    rw [stage_zero,trim_at hY,seed_entry base hh]
    exact (hb.start.total Y hY hh).symm
  | succ i =>
    rw [stage_succ g l y p pad cap q base xs hi,trim_at hY,
      hb.advance i hi Y hY]
    exact edge_sum g l y p _ pad (xs i) (M₀ i) _ q (hb.full i hi Y hY)

theorem finite_on (hb : FiniteRows g η q base xs E M₀ N T Z) (hq : 0 < q) :
    Fast.On q (E 0) (trim (E 0) (seed base)) Z := by
  intro Y hY
  have hh := hb.connected 0 (Nat.zero_le _) Y hY
  rw [trim_at hY,seed_entry base hh,← Fast.exponential hq]
  exact hb.start.price Y hY hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
