module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Reading.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Step.Update

/-! Calibration works equally for the ordinary marked sheet and a sheet
with an auxiliary price on the high marks. Only the private update
is read through the ordinary sheet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Reading

open Network Network.Flow Critical MeasureTheory Filter
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Signed Group3 bits)
open Slot (Room Mass Local SpectralWindow)
open Initial.Window (shrink)
open Letter.Packet.Field.Radial (System)
open Reference (Reader)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg (Cell Detector)
open Stress.Fusion.Odd (Full)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] [Fintype κ]
    {F : Network.Flow.Frame κ} {u q Δ σ γ : ℝ} {η : Wide}
    {Q : FieldLaw 2} {B m : ℕ} {ρ : Group3 →* Equiv.Perm A}
    {X : A × Tag.Bits → Mass F u} {T : Reader (A × Tag.Bits)}
    {s : System Q Δ} {g : Layout F u q} {R : Report.Replacement F u Δ σ}

structure Sheet (η : Wide) (R : Report.Replacement F u Δ σ)
    (g : Layout F u q) (s : System Q Δ) (B : ℕ) where
  rate : ℝ
  room : Room F u η rate
  table : F.Tables
  ordinary : F.Tables
  unmarked : Unmarked η table ordinary
  larger : 1 < B
  pos : 0 < σ
  dimension : 0 ≤ Δ
  orthogonal : Interaction.OrthogonalLaw (normalizedLaw Q)
  full : Full (normalizedKernel Q) Δ
  detector : Detector (1+F.protect)
  test : Fin 2 → Table.Map (Local F u)
  original : Fin 2 → Table.Map (Local F u)
  reads : ∀ i, Initial.Step.Observation room ordinary g (normalizedLaw Q) Δ B i
    (detector.probe Δ) (original i)
  probe : ∀ i, Probe room.fit.one room.upper η i table (F.slice table η.width)
    (detector.probe Δ) (test i)
  invariant : Place.Invariant F (Network.Flow.value F.cost F.period_pos table η.width)
  transfers : Transfers room test
  replaces : Place.Substitute room table R
  normalized : ∀ i, N.eval _ (R.leg i R.base) (test i) = 1

namespace Sheet

variable (C : Sheet η R g s B)

def Matches (X : A → Mass F u) (T : Reader A) :=
  Seen C.room C.test Q Δ B (C.detector.probe Δ) X T

theorem compare {M : Mass F u} (h : Ordinary η M) (i : Fin 2) (n : ℕ) :
    N.eval _ (shrink C.room n M) (C.test i) =
      N.eval _ (shrink C.room n M) (C.original i) :=
  compare_probe (h := C.room) C.unmarked (C.probe i) (C.reads i).probe
    (Ordinary.shrink C.room n h)

theorem initial (hr : Represents g η Δ X T) : C.Matches X T := by
  intro i n a
  exact (C.compare (Reading.ordinary hr s.regular a) i n).trans ((C.reads i).one hr n a)

theorem updated (S : Report.Step F u Δ σ m (A × Tag.Bits) Θ)
    {K : Reference.Channel (width m) (A × Tag.Bits)}
    (ho : S.op = R) (hw : S.η = η) (hR : 1 ≤ S.clearance)
    (hk : S.weights.Realizes K S.mark S.r)
    (hy : Mark.Orbit.project (Report.colors S.mark X) = Report.colors S.mark X)
    (hr : Represents g η Δ X T) :
    C.Matches (S.update S.op.base X) (Letter.Packet.Sensor.step Δ K T) := by
  intro i n a
  have he : Place.Substitute C.room C.table S.op := ho.symm ▸ C.replaces
  have hp := Step.update_probe S hw hR C.invariant he hy (C.probe i) (C.reads i).far n a
  exact hp.trans ((C.compare (direct_ordinary S hr s.regular a) i n).trans
    (Step.direct_step S (C.reads i) hr n hk a))

theorem replace (i : Fin 2) (Y : Fin 2 → Mass F u) (hy : Mark.Orbit.project Y = Y) (n : ℕ) :
    N.eval _ (shrink C.room n (Y i)) (C.test i) =
      N.eval _ (projected R Y i n) (C.test i) := by
  rw [C.probe,C.probe]
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases hz : y ∈ tsupport ⇑(C.detector.probe Δ)
  · exact congrArg ((C.detector.probe Δ) y * ·)
      (C.replaces _ (single_remote F i ((C.reads i).far y hz)) Y hy i n)
  simp only [image_eq_zero_of_notMem_tsupport hz,zero_mul]

theorem scalar (hm : C.Matches X T) (hc : Cell (bits ρ) T) :
    R.scalar Tag.mark R.base (Orbit.project (bits ρ) X) =
      Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.coefficient s T := by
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

end Sheet
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Reading
end
