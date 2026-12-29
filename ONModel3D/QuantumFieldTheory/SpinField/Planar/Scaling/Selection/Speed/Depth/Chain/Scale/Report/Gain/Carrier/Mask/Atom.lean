module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Mask
import Mathlib.Tactic.Ring

/-! Each observation atom has the true glued word mass times the
mass of its independent, fictitious center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open MeasureTheory ProbabilityTheory
open Recovery.Layer.Band.Tree
open Recovery.Letter (Sensor Word)
open UniqueCFT.Report (Law)
open scoped ProbabilityTheory Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {c : Site} {L m n N : ℕ}

private theorem glued_weight (P : Sensor A c L) (h : m ≤ n) (x : Word A m)
    (z : ↥(outer m n) → A) (σ : Ω) :
    (panel P (outer m n) σ).mass z * P.weight x σ = P.weight (glue m n x z) σ := by
  simpa only [extract_glue h, extra_glue] using split_weight P h (glue m n x z) σ

private theorem masked_weight (P : Sensor A c L) (b : Law A) (hm : m ≤ n)
    (y : Word A n) (x : Word A m) (σ : Ω) :
    (mask P b m).weight y σ * P.weight x σ =
      P.weight (glue m n x (extra m y)) σ * ∏ i : ↥(box m), b.mass (extract hm y i) := by
  have hp : panel (mask P b m) (outer m n) σ = panel P (outer m n) σ := by
    apply congrArg Law.array
    funext i
    exact mask_read_of_notMem P b σ (Finset.mem_sdiff.mp i.property).2
  have hx : (mask P b m).weight (extract hm y) σ =
      ∏ i : ↥(box m), b.mass (extract hm y i) := by
    change (∏ i : ↥(box m), ((mask P b m).read σ i.val).mass (extract hm y i)) = _
    exact Finset.prod_congr rfl fun i _ => congrArg (fun q => q.mass (extract hm y i))
      (mask_read_of_mem P b σ i.property)
  rw [← split_weight (mask P b m) hm y σ, hp, hx, ← glued_weight P hm]
  ring

variable [MeasurableSpace A] [MeasurableSingletonClass A]

private theorem mask_left_mass (P : Sensor A c L) (σ : Ω) (x : Word A m) :
    (mask_left P m σ).real {x} = P.weight x σ := by
  rw [mask_left, readout, Kernel.map_apply _ measurable_id, Measure.map_id, coins_mass]
  rfl

private theorem mask_right_mass (P : Sensor A c L) (σ : Ω)
    (z : ↥(outer n N) → A) :
    (mask_right P n N σ).real {z} = (panel P (outer n N) σ).mass z := by
  rw [mask_right, readout, Kernel.map_apply _ measurable_id, Measure.map_id, coins_mass]

theorem mask_atom (P : Sensor A c L) (b : Law A) (ν : ProbabilityMeasure Ω)
    (hm : m ≤ n) (hn : n ≤ N) (y : Word A n) (x : Word A m) (z : ↥(outer n N) → A) :
    (sample P b m n N ν).real {(y, x, z)} =
      P.mass ν (glue n N (glue m n x (extra m y)) z) *
        ∏ i : ↥(box m), b.mass (extract hm y i) := by
  have he := (mask_joint P b m n N ν).event y ({x} ×ˢ {z}) (by measurability)
  rw [show (fun p : Word A n × Word A m × (↥(outer n N) → A) => (p.1, p.2.1, p.2.2)) =
    id from rfl, Measure.map_id, Set.singleton_prod_singleton, Set.singleton_prod_singleton] at he
  rw [he, Sensor.mass, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [Kernel.prod_apply, ← Set.singleton_prod_singleton, measureReal_prod_prod,
    mask_left_mass, mask_right_mass,
    ← mul_assoc, masked_weight P b hm, ← glued_weight P hn]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
