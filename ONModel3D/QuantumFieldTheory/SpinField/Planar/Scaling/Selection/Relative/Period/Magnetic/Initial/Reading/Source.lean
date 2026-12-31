module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Reading.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Reading.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Normal.Extend

/-! A single compact detector and the projected replacement identity
identify the scalar used by the analytic report with the coefficient
of the physical letter reader. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Reading

open Network Network.Flow Finset Critical MeasureTheory Filter
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Signed Group3 bits)
open Slot (Room Mass Local SpectralWindow)
open Initial.Window (shrink)
open Letter.Packet.Field.Radial (System)
open Reference (Reader)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg (Cell Detector coefficient)
open Stress.Fusion.Odd (Full)
open scoped Classical Topology

variable {κ A : Type} [Fintype A] [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Network.Flow.Frame κ} {u q Δ σ : ℝ} {η : Wide} {o : F.Tables}
    {Q : FieldLaw 2} {B k : ℕ} {ρ : Group3 →* Equiv.Perm A}
    {h : Room F u η (F.ratio.val^(Δ+2*σ))} {p : Slot.Placement F u}
    {v : SpectralWindow o η Δ (F.ratio.val^(Δ+2*σ))}
    {X : A × Tag.Bits → Mass F u} {T : Reader (A × Tag.Bits)}
    {s : System Q Δ} {g : Layout F u q}

structure Data (h : Room F u η (F.ratio.val^(Δ+2*σ))) (p : Slot.Placement F u)
    (v : SpectralWindow o η Δ (F.ratio.val^(Δ+2*σ))) (k : ℕ)
    (g : Layout F u q) (s : System Q Δ) (B : ℕ) where
  larger : 1 < B
  pos : 0 < σ
  dimension : 0 ≤ Δ
  orthogonal : Interaction.OrthogonalLaw (normalizedLaw Q)
  full : Full (normalizedKernel Q) Δ
  detector : Detector (1+F.protect)
  test : Fin 2 → Table.Map (Local F u)
  reads : ∀ i, Initial.Step.Observation h o g (normalizedLaw Q) Δ B i (detector.probe Δ) (test i)
  transfers : Transfers h test
  replaces : Normal.Replaces h p o k
  normalized : ∀ i, N.eval _ ((Report.source h p v k).leg i (Report.source h p v k).base)
    (test i) = 1

namespace Data

variable (C : Data h p v k g s B)
local notation "R" => Report.source h p v k

def Matches (X : A → Mass F u) (T : Reader A) :=
  Seen h C.test Q Δ B (C.detector.probe Δ) X T

theorem initial (hr : Represents g η Δ X T) : C.Matches X T :=
  fun i => (C.reads i).one hr

theorem replace (i : Fin 2) (Y : Fin 2 → Mass F u) (hy : Mark.Orbit.project Y = Y) (n : ℕ) :
    N.eval _ (shrink h n (Y i)) (C.test i) =
      N.eval _ (projected R Y i n) (C.test i) := by
  rw [(C.reads i).probe,(C.reads i).probe]
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases hz : y ∈ tsupport ⇑(C.detector.probe Δ)
  · exact congrArg ((C.detector.probe Δ) y * ·)
      (C.replaces _ (single_remote F i ((C.reads i).far y hz)) Y hy i n)
  simp only [image_eq_zero_of_notMem_tsupport hz,zero_mul]

theorem scalar (hm : C.Matches X T) (hc : Cell (bits ρ) T) :
    (R).scalar Tag.mark (R).base (Orbit.project (bits ρ) X) = Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.coefficient s T := by
  have h₀ := C.reads 0
  have hu := Seen.leading s C.orthogonal C.full C.dimension C.larger h₀.odd h₀.ratio
    (a := C.detector) hm hc
  let Y := Mark.Orbit.project (Report.colors Tag.mark X)
  have ht := hu.project C.transfers 0
  have hb : 1 < F.ratio.val := by rw [h₀.ratio]; exact_mod_cast C.larger
  have hl := scalar_limit R (C.test 0) hb C.pos Y 0 (C.normalized 0)
  have hy : Mark.Orbit.project Y = Y := Mark.Orbit.idempotent _
  rw [Report.Replacement.scalar,ContinuousLinearMap.comp_apply,Orbit.colors_project]
  exact tendsto_nhds_unique hl (ht.congr fun n => congrArg (_ * ·) (C.replace 0 Y hy n))

end Data
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Reading
end
