module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Local.Admit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Fixed.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.JointPaid
import Mathlib.Tactic.Linarith

/-! Recover the annular payment from fixed cylinders of the actual local trial. -/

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

set_option maxHeartbeats 1800000 in
theorem Funding.localPaid (h : Product.Scheme P.menu H T₁ θ)
    (hr : r.kernel = rule y.interior 0)
    (hd : Disclosure (b ∘ Prod.snd) s) (hs : Canonical A r J s)
    (hA : P.menu.Available (s := s) u x l hν t D₀)
    (hq : Product.Quotes u l hν t D₀ H T₁ θ)
    (hN : f.rates.M ≤ N) {z : Calibration.Series β y.interior N f.rates.H}
    (hi : LocalInputs f.rates (Sample.family r.kernel u hν D₀) l t s y z) :
    LocalAdmits f.rates ν β K t s q ∧ Product.Paid q T₁ (f.mass H T₁) (T₁*(2*(T₁^4)⁻¹)) 1 := by
  refine ⟨⟨P.menu.positive,y,ι,l,inferInstance,_,N,hN,z,hi⟩,?_⟩
  obtain ⟨_,_,_,δ,hδ,hf⟩ := History.uniform_records t
  have hp (w : Word A m) (j : A) : f.floor ≤ (r.kernel w).mass j / 2 := by
    rw [hr]
    exact f.paid _ _
  have hb : Growth.Private.Budget t s K y.interior δ f.rates.d f.rates.E :=
    ⟨hr,hd,hδ,hf,f.rates.rate,f.rates.cost⟩
  obtain ⟨_,hW,_,hV⟩ := hi.launch P.menu.positive 0 0 f.positive hp hb
  have hM : 0 < f.rates.M := lt_of_lt_of_le (by decide : 0 < 1025) f.rates.order
  have hT : 1 ≤ T₁ := (by norm_num : (1:ℝ) ≤ 100).trans h.large
  have hu := low_rate h.large
  have he : Product.Tested (Sample.family r.kernel u hν D₀) l t T₁
      (floorAt f.floor (Product.Chart.capacity m H)) (T₁^(-(24:ℝ))) 1 :=
    Product.tested h hd hs hA hq hW
  have hB : 1 < (width m:ℝ) := by
    have hm := P.menu.positive
    exact_mod_cast (show 1 < width m by unfold width; omega)
  have hV₀ := Experiment.words (hV.boxes hB f.rates.localPositive) hB hM
  intro I _ p hp d
  exact Product.tested_words (A := A) (U := U) (q := q) hW hV₀
    (floorAt_pos f.positive _) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hT) _)
    hu.1 hu.2.1 hu.2.2.1 hT zero_le_one he p hp d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
