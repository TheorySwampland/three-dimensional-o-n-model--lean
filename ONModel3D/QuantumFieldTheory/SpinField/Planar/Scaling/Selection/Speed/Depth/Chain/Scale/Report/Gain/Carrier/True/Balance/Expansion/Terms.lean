module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Predictor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Transport
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator

/-! The positive orders of the finite likelihood jet give the desired potential terms after prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference NonGaussian
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine grouped le_combine)
open Recovery.Letter.Restart.Symmetry (Group3)
open Critical.Cut (box_subset)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive Hilbert)
open Meet.Taylor (table)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open Feedback (summed)
open Tier (Route average Respects)
open Spin.Drive (Adjacent)
open Real (log)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {X I : Type} [Fintype X]

def markedJet (p : UniqueCFT.Report.Law X) (u : X → I) (t : ℕ) (E W : X → ℝ) :=
  ∑ i ∈ Ico 1 (t+1), ((i:ℝ)+1)⁻¹ • Fibre.response p u i E W

theorem markedJet_sees (p : UniqueCFT.Report.Law X) (u : X → I) (t : ℕ) (E W : X → ℝ) :
    Sees u (markedJet p u t E W) := by
  intro x y h
  simp only [markedJet,Finset.sum_apply,Pi.smul_apply,response_sees p u _ E W h]

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {q q' : Letters A} {r : Route A (Word A m)}
    {J : Word A m → UniqueCFT.Report.Law U} {b : U → A} {G : Book (Word A m) U}
    {hq : ∀ S x, 0 < entries q S x} {hq' : ∀ S x, 0 < entries q' S x}
    {β : Group3 →* Equiv.Perm A} {H : ∀ r, Word A r → ℝ}

theorem Track.marked (t : Track A r J b G) (hr : r.kernel = Meet.Terminal.rule hc 0)
    (hs : Image (tape (blockTable q hq m N) J) (table q' hq' (box N)) (terminal (b ∘ Prod.snd)))
    (d : ℕ) (H : ∀ r, Word A r → ℝ) :
    predictor (tape (blockTable q hq m N) J) (b ∘ Prod.snd) hq'
      (markedJet (tape (blockTable q hq m N) J) (terminal (b ∘ Prod.snd)) d
        (energy H (combine N m) ∘ Fibre.fine) (central m N H ∘ Fibre.fine)) =
      ∑ i ∈ Ico 1 (d+1), (Hilbert.tests q').expand (box N) (potential hc hq N i H) := by
  rw [predictor]
  simp only [← Meet.Correction.expand_apply,← map_sum]
  refine congrArg _ (funext fun y => ?_)
  obtain ⟨x,rfl⟩ := hs.surj y
  rw [← hs.expect,expect_known _ (markedJet_sees _ _ _ _ _)]
  simp only [markedJet,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun i _ => Fibre.potential t hr hq x H i

theorem project_terms (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hK : Respects β K) (hs : Tier.Symmetric β q) (hz : Tier.Symmetric β q')
    (h : Invariant β H) (N t : ℕ) :
    hz.projection hK (∑ i ∈ Ico 1 t, (Hilbert.tests q').expand (box N) (potential hc hq N i H)) =
      ∑ i ∈ Ico 1 t, (Hilbert.tests q').expand (box N) (potential hc hq N i H) := by
  rw [map_sum]
  exact sum_congr rfl fun _ _ => potential_project hc hq hK hs hz h _ _

omit [Nonempty A] in
theorem fixed_terms (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hq' : ∀ S x, 0 < entries q' S x) (N t : ℕ) (H : ∀ r, Word A r → ℝ) :
    FixedOn hq' N (∑ i ∈ Ico 1 t, (Hilbert.tests q').expand (box N) (potential hc hq N i H)) := by
  intro j hj
  rw [map_sum]
  exact sum_congr rfl fun _ _ => fixed_expand hq' _ j hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
