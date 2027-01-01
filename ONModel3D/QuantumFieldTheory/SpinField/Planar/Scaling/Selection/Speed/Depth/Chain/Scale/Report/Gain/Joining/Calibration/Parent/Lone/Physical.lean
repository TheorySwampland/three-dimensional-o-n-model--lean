module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Lone.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Lone.Inside

/-! On the actual unmarked propagation, restore the signed singleton row
inside the tested marked sum, including every complete finite boundary block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Lone

open Finset Network Network.Flow Acceleration
open Slot (Mass)
open Network.Eliminate (low)
open Letter.Period.Magnetic.Report (zone vacuum)
open Precision.Raise (Tracks)
open Cluster (Scheme)
open Lag (Collar)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Gap.Broad (Buffer Solution)
open Meet.Terminal (rule)
open Turn
open Precision.Circuit (Full Controlled scattered)
open scoped Classical

variable {κ A : Type} [Fintype A] [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} {Q : FieldLaw 2} {Δ p d σ u r H δ t C J T : ℝ}
    [FiniteDimensional ℝ (low Q Δ p)] {m n k j : ℕ}
    (X : High.Supply κ Q Δ p d u η)
    {gap : High.Supply.Gap σ Q Δ d} {v : Table.Map X.F.Tone}
    {s : High.Interpret.Stamp X.h X.m.a X.o v}
    (g : Scheme X.F u r H δ m n) (l : Length X.F u r δ)
    {U : A → Mass X.F u} {K : Reference.Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {b : Buffer X.F m u (Length.width X.F δ) t}
    (y : Solution b X.h (X.F.put X.o η.width v) U hc J C)
    (p₀ : Law A) (D : Entries A X.F (r*(1/2+δ)) r) (z : Site) (pad : A)
    (B : Bundle.Activity X.F u r) (q : ℝ)
    {M : Finset Site} {S : Finset (Finset Site)} {P : Site → Word A m → Law A}

local notation "x" => Bundle.duplicate X.F u r (X.arc k v) B
local notation "V" => Finset.filter (fun e : Draw.Marked => Register.size (Sigma.fst e) = 1) (Draw.choices m H S (Singleton.singleton z))
local notation "L" => (fun _ : Site => rule hc 0)

set_option maxHeartbeats 1400000 in
theorem physical (hs : X.Observed gap j v s) (hP : Controlled l y p₀ D M P)
    (hz : z ∈ M) (hf : Full m {z} S) (c : Collar X.F u r (r*δ/10) n)
    (hw : (width m:ℝ) = X.F.ratio.val^(n+k))
    {O : Family} (hO : Symmetry.Cube.Cover X.F (r*(1/2+δ)) O)
    (ht : 0 ≤ t) (ht' : t < 1/2)
    (hK : Carrier.Spin.Central m (Gap.Local.border m t) (rule hc))
    (hu : ∑ a, U a = vacuum X.F u η) (hx : Tracks g D x S q T)
    (a : ↥({z} : Finset Site) → A) :
    view X.h (X.F.put X.o η.width v) g.room z O r
      (linear g l y p₀ D pad x q {z} a + ∑ e ∈ V, Draw.price e.1 •
        Precision.Circuit.value g η (zone m t) pad P L l.edge l.small l.lattice D U M x
          (fun Y => Law.array (fun _ : ↥Y => p₀)) q {z} e a) =
    view X.h (X.F.put X.o η.width v) g.room z O r
      (∑ e ∈ V, Draw.price e.1 •
        scattered g η (zone m t) pad P L l.edge l.small l.lattice D U M {z} e a) :=
  swap_narrow g l y p₀ D z pad x q hP hz hf c hw hO (Gap.invariant s hs.magnetic.similar)
    ht ht' hK hu hx (fun _ => aligned X hs k B _) a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Lone
end
