module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Fixed.Finance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Shell.Quotes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Buffer.Trial

/-! Use the physical word limit to test every nested arrangement on a common mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment

open MeasureTheory Filter Reference StatisticalMechanics NonGaussian Carrier
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open History (Stage Disclosure)
open Passage.Cover (Canonical)
open scoped Classical Topology

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m N L : ℕ} {κ η χ c fee C : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {r : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Balance.Book (Word A m) U} {s : List (Stage (Word A m × U))}
    {t : Balance.Track A r J b G} {P : Seed.Single.Pair ν m s.length η χ c}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}

open Critical
open Equator.Rigid (normalizedLaw)
open Translation (Tilt Weights)
open Translation.Placement (Outer Decoder Index)
open Reading (Panel groupedReader)
open Meet.Restart (Tight)
open Spectrum (Base)
open Shield.Frontier.Letter
open Real (exp)
open Selection.Letter.Packet.Field.Radial (System)
open Physical.Stationary.Measured (UpperSeries LowerSeries)
open Physical.TreeLaw (Marginals)
open Depth.Radial.Magnetic.Word.Restore

variable {v : LatticeFamily} {F : RealTest} {Q : FieldLaw 2} {Δ : ℝ}

open Shield.Raw.Gate (low_rate floorAt floorAt_pos)
open Shield.Frontier.Letter.Physical.TreeLaw (Rules)
open Shield.Cascade.Placement (BufferPayable)
open Shield.Lattice (Menu)
open Real (exp log)

variable {T₁ H θ : ℝ} {ι : Type} {l : Filter ι} [l.NeBot]
    {u : ι → Sample A m} {D₀ : ι → Rules A m} {x : ∀ j, Profile ν r κ η (u j).depth}
    {β : Group3 →* Equiv.Perm A} {q : Letters A} {y : Base β K q}
    (f : Funding hν t s P hc L κ C fee)

set_option maxHeartbeats 1600000 in
theorem Funding.buffer_paid {α ν₁ : ℝ} (hν₁ : 0 < ν₁)
    (h : Product.Scheme P.menu H T₁ θ) (hP : h.Budget (Product.strength ν₁) α)
    (hstrict : Trace.Strict q)
    (hd : Disclosure (b ∘ Prod.snd) s) (hs : Canonical A r J s)
    (hA : P.menu.Available (s := s) u x l hν t D₀)
    (hq : Product.BufferQuotes (Product.strength ν₁) α u l hν t D₀ H T₁ θ)
    {z : Calibration.Series β hc N f.rates.H}
    (hi : Preliminary f.rates l (Sample.family r.kernel u hν D₀) t s z q f.floor) :
    Product.BufferPaid q T₁ (f.testFloor H T₁ ν₁) (T₁*(2*Product.reserve T₁ ν₁)) α ∧
      (∃ C > (0:ℝ), Passage.Collar q f.rates.depth (f.rates.d/2) C) ∧
      (0 < N → Passage.covers r q f.rates.d
        (Passage.Cover.price f.rates.depth f.rates.d f.rates.E)) := by
  obtain ⟨_,_,⟨hW⟩,hwide,hV⟩ := hi
  have hT : 1 ≤ T₁ := (by norm_num : (1:ℝ) ≤ 100).trans h.large
  have hu := Product.reserve_spec h.large hν₁
  refine ⟨?_,Passage.wide_limit hW hwide.wide hV hstrict,
    fun hN => Passage.Cover.actual hW P.menu.positive hN hs hstrict hV hwide.stages⟩
  exact Product.buffered_words hW hV
    (floorAt_pos f.positive _) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hT) _)
    hu.1 hu.2.1 hu.2.2.1 hT hP.positive.le
    (Product.buffered_tested h hP hd hs hA hq hW)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
