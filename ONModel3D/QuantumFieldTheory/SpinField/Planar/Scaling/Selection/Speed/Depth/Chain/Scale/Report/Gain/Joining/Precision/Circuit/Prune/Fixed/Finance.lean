module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Rate.Quotes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Rate.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Rate.Weaken
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Fixed.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Fixed.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.JointPaid

/-! Pay the annular test from the preliminary limit, without first deriving the volume estimate used for admission. -/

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
open Shield.Cascade.Placement (Payable)
open Shield.Lattice (Menu)
open Real (exp log)

variable {T₁ H θ : ℝ} {ι : Type} {l : Filter ι} [l.NeBot]
    {u : ι → Sample A m} {D₀ : ι → Rules A m} {x : ∀ j, Profile ν r κ η (u j).depth}
    {β : Group3 →* Equiv.Perm A} {q : Letters A} {y : Base β K q}
    (f : Funding hν t s P hc L κ C fee)

def Funding.testFloor (H T₁ α : ℝ) :=
  floorAt f.floor (Product.Chart.capacity m H) * T₁^(-Product.strength α)/2

theorem Funding.testFloor_pos (H α : ℝ) (hT : 0 < T₁) : 0 < f.testFloor H T₁ α :=
  half_pos (mul_pos (floorAt_pos f.positive _) (Real.rpow_pos_of_pos hT _))

set_option maxHeartbeats 1600000 in
theorem Funding.first_paid {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1)
    (h : Product.Scheme P.menu H T₁ θ) (hP : h.Allows (Product.strength α))
    (hstrict : Trace.Strict q)
    (hd : Disclosure (b ∘ Prod.snd) s) (hs : Canonical A r J s)
    (hA : P.menu.Available (s := s) u x l hν t D₀)
    (hq : Product.QuotesAt (Product.strength α) u l hν t D₀ H T₁ θ)
    {z : Calibration.Series β hc N f.rates.H}
    (hi : Preliminary f.rates l (Sample.family r.kernel u hν D₀) t s z q f.floor) :
    Product.Paid q T₁ (f.testFloor H T₁ α) (T₁*(2*(T₁^4)⁻¹)) α ∧
      (∃ C > (0:ℝ), Passage.Collar q f.rates.depth (f.rates.d/2) C) ∧
      (0 < N → Passage.covers r q f.rates.d
        (Passage.Cover.price f.rates.depth f.rates.d f.rates.E)) := by
  obtain ⟨_,_,⟨hW⟩,hwide,hV⟩ := hi
  have hT : 1 ≤ T₁ := (by norm_num : (1:ℝ) ≤ 100).trans h.large
  have hu := Product.reserve_spec h.large hα
  have he : Product.Tested (Sample.family r.kernel u hν D₀) l t T₁
      (floorAt f.floor (Product.Chart.capacity m H)) (T₁^(-Product.strength α)) 1 :=
    Product.tested_at h hP hd hs hA hq hW
  refine ⟨?_,Passage.wide_limit hW hwide.wide hV hstrict,
    fun hN => Passage.Cover.actual hW P.menu.positive hN hs hstrict hV hwide.stages⟩
  have hp : Product.Paid q T₁ (f.testFloor H T₁ α) (T₁*(2*Product.reserve T₁ α)) 1 :=
    Product.tested_words hW hV
      (floorAt_pos f.positive _) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hT) _)
      hu.1 hu.2.1 hu.2.2.1 hT zero_le_one he
  intro I _ v hv d
  exact Product.Paid.dilute (q := q) hp
    (mul_pos (zero_lt_one.trans_le hT) (mul_pos zero_lt_two hu.1)) hα hα' hu.2.2.2 v hv d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
