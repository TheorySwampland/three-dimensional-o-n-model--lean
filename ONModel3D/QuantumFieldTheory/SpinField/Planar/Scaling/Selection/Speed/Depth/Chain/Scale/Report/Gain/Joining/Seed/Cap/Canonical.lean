module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Product

/-! Read the genuine exterior product on the reflected record.
Bounding the measurable extension also fixes its values at unused
coordinates without altering any sampled value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical
open Planar.Recovery
open Planar.Recovery.Cell (Row atom)
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2

open NonGaussian
open Equator.Rigid (axialUnit normalizedLaw)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter.Restart (wide)
open Joining.Experiment.Reading (shrink reciprocalWidth)
open Selection.Letter.Packet.Field.Annulus (move_preserving measurable_move)
variable {S : LatticeFamily} {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ : ℝ}
    {z : Spacing → Spacing} {m R L : ℕ} {v : Site}

open Selection.Letter.Packet.Field.Annulus (move_add move_zero)
open QFTInfra.Foundation (Point)
open Recovery.Smooth.Exterior (information)
open Recovery.Smooth.Exterior.Ball (Compact)
open Stress.Multiple.Expansion.Window (kelvin kelvin_acts)

namespace Inversion


open UniqueCFT.Kelvin (Good)
open Reference (Reader)
open Translation.Placement (Outer install margin)
open Recovery.Smooth.Exterior (information_mono)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Meet.Restart (Tight)
open Selection.Letter.Packet.Sensor (D)

variable {A : Type} [Fintype A] [Nonempty A] {Y : Reader (Recovery.Letter.Word A m)} {μ : FieldLaw 2} {r n N : ℕ}
    {Z : Finset Site}

open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Joining.Experiment.Reading (weighted)
variable {w : ↥(Z ∪ box N) → Word A m → ℝ}

omit [Nonempty A] in
theorem payoff (Δ : ℝ) (hy : Tight Y) (d : Outer μ Y n N Z)
    (hm : 2*(width R:ℝ) + ‖v‖ ≤ margin n)
    (hr : 2*width R+1 ≤ r) (hv : ∀ i ∈ box r, v+i ∈ Z ∪ box N)
    (hw : ∀ z a, w z a ∈ Set.Icc (1/2:ℝ) (3/2)) :
    ∃ g : (Probe → ℝ) → ℝ, Measurable g ∧
      (∀ x, g x ∈ Set.Icc (0:ℝ) (cap (Z ∪ box N))) ∧
      ∀ ω, weighted (install d) w (position hv) 1 (shrink Δ m ω) =
        g (Reference.Reflection.read (reflectedAt Δ) (center Δ m R v ω)) := by
  obtain ⟨f,hf,he⟩ := Recovery.Smooth.Exterior.Ball.factor
    (observable (w := w) hy d hm hr hv)
  let C := cap (Z ∪ box N)
  let g := fun x => max 0 (min C (f (decode Δ m R v x)))
  refine ⟨g,measurable_const.max (measurable_const.min
    (hf.comp (measurable_decode ..))),fun x =>
      ⟨le_max_left _ _,max_le (cap_pos _).le (min_le_left _ _)⟩,?_⟩
  intro ω
  unfold g
  have hf₀ := congrFun he (shrink Δ m ω)
  rw [Function.comp_apply] at hf₀
  rw [decode_center,← hf₀]
  obtain ⟨hl,hu⟩ := bounded hw d hv (shrink Δ m ω)
  rw [min_eq_right hu,max_eq_right hl]

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end

/-! The doubled scalar is independent of any choices made when
extending the payoff. Agreement after recentering determines both
marginals of the genuine joint record. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical
open Planar.Recovery
open Planar.Recovery.Cell (Row atom)
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2

open NonGaussian
open Equator.Rigid (axialUnit normalizedLaw)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter.Restart (wide)
open Joining.Experiment.Reading (shrink reciprocalWidth)
open Selection.Letter.Packet.Field.Annulus (move_preserving measurable_move)
variable {S : LatticeFamily} {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ : ℝ}
    {z : Spacing → Spacing} {m R L : ℕ} {v : Site}

open Selection.Letter.Packet.Field.Annulus (move_add move_zero)
open QFTInfra.Foundation (Point)
open Recovery.Smooth.Exterior (information)
open Recovery.Smooth.Exterior.Ball (Compact)
open Stress.Multiple.Expansion.Window (kelvin kelvin_acts)

namespace Inversion


open UniqueCFT.Kelvin (Good)
open Selection.Letter.Packet.Sensor (D)

open Recovery.Layer.Match
variable {f g : (Probe → ℝ) → ℝ}

theorem canonical (hp : Sphere.Positive (normalizedLaw Q) Δ) (hΔ : Stress.ConformalLaw Q Δ)
    (hf : Measurable f) (hg : Measurable g)
    (he : ∀ ω, f (Reference.Reflection.read (reflectedAt Δ) (center Δ m R v ω)) =
      g (Reference.Reflection.read (reflectedAt Δ) (center Δ m R v ω))) :
    common f (normalizedLaw Q) Δ = common g (normalizedLaw Q) Δ := by
  have hd : Reference.Reflection.FinitePositive (normalizedLaw Q) direct (reflectedAt Δ) :=
    radial hp (Sphere.conformal_map hΔ _) Prod.fst
      (f := fun i : Probe => i.2.val) (fun i => i.2.property)
  have hc := center_preserving hΔ m R v
  have hm := Reference.Reflection.measurable_read (reflectedAt Δ)
  have ha : ∀ᵐ x ∂(normalizedLaw Q).toMeasure.map (Reference.Reflection.read (reflectedAt Δ)),
      f x = g x := by
    have hu := (ae_map_iff (μ := (normalizedLaw Q).toMeasure)
      (p := fun x => f x = g x) (hm.comp hc.measurable).aemeasurable
      (measurableSet_eq_fun hf hg)).mpr (.of_forall he)
    rw [← Measure.map_map hm hc.measurable,hc.map_eq] at hu
    exact hu
  have hb := ha
  rw [← hd.marginal] at hb
  refine integral_congr_ae ?_
  filter_upwards [ae_of_ae_map hm.aemeasurable ha,
    ae_of_ae_map (Reference.Reflection.measurable_read direct).aemeasurable hb] with ω h₁ h₂
  rw [h₁,h₂]

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
