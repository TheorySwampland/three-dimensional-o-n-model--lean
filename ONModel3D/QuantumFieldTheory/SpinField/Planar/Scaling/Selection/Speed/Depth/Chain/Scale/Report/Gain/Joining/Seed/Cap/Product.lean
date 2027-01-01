module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Decode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Install
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Deleting a translated box leaves every active sensor outside
the cap. The central and transported cells have different support
certificates, and the latter require only the fixed margin. -/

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

variable {A : Type} [Fintype A] {Y : Reader A} {μ : FieldLaw 2} {r n N : ℕ}
    {Z : Finset Site}

theorem far {i : Site} (hi : i-v ∉ box r) (hr : 2*width R+1 ≤ r) :
    Metric.closedBall (Recovery.Smooth.Exterior.Ball.origin i) (1/2) ⊆ outside v R := by
  intro x hx
  have hh := norm_sub_le (embed i - x) (embed v - x)
  rw [sub_sub_sub_cancel_right,← map_sub,embed_norm,norm_sub_rev (embed i) x,
    norm_sub_rev (embed v) x] at hh
  have hd : ‖x-embed i‖ ≤ 1/2 := by
    have he : Recovery.Smooth.Exterior.Ball.origin i = embed i := by
      funext j
      exact one_mul _
    rw [he,Metric.mem_closedBall,dist_eq_norm] at hx
    exact hx
  have hu : ((2*width R+1:ℕ):ℝ) ≤ r := Nat.cast_le.mpr hr
  rw [Critical.mem_box_norm] at hi
  push_cast at hu
  change 2*(width R:ℝ) ≤ ‖x-embed v‖
  linarith only [hh,hd,hu,not_le.mp hi]

theorem margin_at (R : ℕ) (v : Site) :
    ∀ᶠ n in atTop, 2*(width R:ℝ) + ‖v‖ ≤ margin n := by
  have ht : Tendsto (fun n : ℕ => n/16) atTop atTop :=
    tendsto_atTop.mpr fun k => (eventually_ge_atTop (16*k)).mono fun _ h => by omega
  have hr : Tendsto Translation.radius atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  exact (tendsto_natCast_atTop_atTop.comp (hr.comp ht)).eventually_ge_atTop _

theorem remains (hy : Tight Y) (d : Outer μ Y n N Z)
    (hm : 2*(width R:ℝ) + ‖v‖ ≤ margin n)
    (hr : 2*width R+1 ≤ r) (hv : ∀ i ∈ box r, v+i ∈ Z ∪ box N)
    (z : ↥(Z ∪ box N)) (hz : z ∈ Extract.outside (position hv)) (a : A) :
    Measurable[information (outside v R)] (fun ω => ((install d).read ω z.val).mass a) := by
  by_cases hi : z.val ∈ box N
  · have he : z.val-v ∉ box r := by
      intro ha
      exact (mem_sdiff.mp hz).2 (mem_image.mpr
        ⟨⟨_,ha⟩,mem_univ _,Subtype.ext (add_sub_cancel _ _)⟩)
    simp only [Translation.Placement.central d hi]
    exact (hy.read _ a).mono (information_mono (far he hr)) le_rfl
  have hu := (mem_union.mp z.property).resolve_right hi
  simp only [Translation.Placement.external d hu hi]
  refine ((d z.val hu hi).local_read a).mono (information_mono ?_) le_rfl
  intro x hx
  have he := norm_le_norm_sub_add x (embed v)
  rw [embed_norm] at he
  change (margin n:ℝ) ≤ ‖x‖ at hx
  change 2*(width R:ℝ) ≤ ‖x-embed v‖
  linarith only [hx,hm,he]

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end

/-! The averaged exterior product is a bounded magnetic reading
with an explicit bound independent of the position of the deletion. -/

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
theorem observable (hy : Tight Y) (d : Outer μ Y n N Z)
    (hm : 2*(width R:ℝ) + ‖v‖ ≤ margin n)
    (hr : 2*width R+1 ≤ r) (hv : ∀ i ∈ box r, v+i ∈ Z ∪ box N) :
    Measurable[information (outside v R)] (weighted (install d) w (position hv) 1) := by
  let : MeasurableSpace (Field 2) := information (outside v R)
  refine Measurable.div_const ?_ _
  exact Finset.measurable_fun_prod _ fun z hz => Finset.measurable_fun_sum _ fun a _ =>
    (remains hy d hm hr hv z hz a).mul measurable_const

def cap (S : Finset Site) := (3/2:ℝ)^S.card

theorem cap_pos (S : Finset Site) : 0 < cap S := pow_pos (by norm_num) _

omit [Nonempty A] in
theorem bounded (hw : ∀ z a, w z a ∈ Set.Icc (1/2:ℝ) (3/2))
    (d : Outer μ Y n N Z) (hv : ∀ i ∈ box r, v+i ∈ Z ∪ box N) (ω : Field 2) :
    weighted (install d) w (position hv) 1 ω ∈ Set.Icc (0:ℝ) (cap (Z ∪ box N)) := by
  have hl (z : ↥(Z ∪ box N)) : 0 ≤ ((install d).read ω z.val).mean (w z) :=
    Law.mean_nonneg _ fun a => le_trans (by norm_num) (hw z a).1
  have hu (z : ↥(Z ∪ box N)) : ((install d).read ω z.val).mean (w z) ≤ 3/2 :=
    Law.mean_le _ fun a => (hw z a).2
  rw [weighted,div_one]
  refine ⟨prod_nonneg fun z _ => hl z,(prod_le_prod₀ (fun z _ => hl z)
    (fun z _ => hu z)).trans ?_⟩
  rw [prod_const,cap]
  exact pow_le_pow_right₀ (by norm_num) ((card_le_univ _).trans_eq (Fintype.card_coe _))

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
