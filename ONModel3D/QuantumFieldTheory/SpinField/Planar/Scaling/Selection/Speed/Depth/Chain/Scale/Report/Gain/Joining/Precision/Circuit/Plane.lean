module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Local

/-! Evaluate each output on its canonical finite catalogue and identify it with every sufficiently large finite trial. -/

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


def plane (q : ℝ) : Entries A F (r*(1/2+δ)) r :=
  fun Y => step g l y p d pad x Y P q (catalogue m H Y) Y

theorem step_local {Y : Finset Site} (hm : Y ⊆ M) (hs : Draw.Covers m H Y S) (q : ℝ) :
    step g l y p d pad x M P q S Y = plane g l y p d pad x P q Y := by
  rw [plane,step,step,next,next,choices_eq hs (covers m g.nonneg Y)]
  refine congrArg (_ + ·) (sum_congr rfl fun e _ => ?_)
  rw [value_local g η (zone m t) pad P (fun _ => rule hc 0) l.edge l.small l.lattice d U M x
    (fun V => Law.array (fun _ : ↥V => p)) hm (Finset.Subset.refl Y) q e]

theorem plane_sum {Y : Finset Site} (hs : Draw.Covers m H Y S) (q : ℝ) :
    Bundle.extend F r g.room Y (∑ c, plane g l y p d pad x P q Y c) =
      ∑ i : ↥(Draw.choices m H S Y), Draw.selected g η q x i := by
  rw [← step_local g l y p d pad x Y P (Finset.Subset.refl Y) hs q]
  exact step_sum g l y p d pad x Y P hs q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
