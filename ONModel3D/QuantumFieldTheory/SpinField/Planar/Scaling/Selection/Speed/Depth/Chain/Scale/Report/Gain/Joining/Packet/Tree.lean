module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Tree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Advance
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Tree.Sum
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Window.Expansion

/-! A positive power on the entire stationary Hilbert space is a single posterior with one copy of each fine translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Letter.Packet.Field
open Reference Meet MeasureTheory Filter Stress
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine extent grid)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A : Type} [Fintype A] {m : ℕ} {K : Channel (width m) A} {a Δ : ℝ}

open Reading Reading.Orbit Restart.Layer LocalTest

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {hk : K.push q = q} (hh : Homogeneous q)


theorem expand_advance (hk : K.push q = q) (f : Hilbert q) :
    Carrier.advance hh (Reverse.positive hk) hk f =
      ∑ i ∈ box m, Orbit.step hk (Restart.Layer.translate hh i f) := by
  rw [Carrier.advance_apply,Carrier.blockSum_apply,map_sum]
  exact Finset.sum_coe_sort (box m) (fun i => Orbit.step hk (Restart.Layer.translate hh i f))

theorem whole (hk : K.push q = q) (t : ℕ) (F : Hilbert q) :
    (Carrier.advance hh (Reverse.positive hk) hk ^ (t+1)) F =
      ∑ i ∈ box (extent m t), (Orbit.step hk ^ (t+1))
        (Restart.Layer.translate hh i F) := by
  induction t with
  | zero => rw [pow_one,pow_one,Tree.extent,expand_advance]
  | succ t ih =>
    rw [pow_succ' (Carrier.advance hh (Reverse.positive hk) hk),mul_apply_eq_comp,expand_advance,ih,Tree.extent,Letter.Packet.Field.cube_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Letter.Packet.Window.move_posterior hk hh,Restart.Layer.translate_add,ContinuousLinearMap.comp_apply,
      pow_succ' _ (t+1),mul_apply_eq_comp]


variable {μ : FieldLaw 2} {W : Reader A}

theorem tree (hk : K.push q = q) (hh : Homogeneous q)
    (hc : Mixing.Interior K) (hμ : ConformalLaw μ Δ) (hw : Realizes μ Δ K q W a) (t : ℕ) :
    let r := Tree.extent m t
    ∃ J : Channel (width r) A, ∃ hj : J.push q = q,
      Mixing.Interior J ∧ (∀ i ∈ J.cell, ‖i‖ + 1/2 ≤ (width r:ℝ)*a) ∧
      Realizes μ Δ J q W a ∧
      ∀ F : Hilbert q, (Carrier.advance hh (Reverse.positive hk) hk ^ (t+1)) F =
        ∑ i ∈ box r, Orbit.step hj (Restart.Layer.translate hh i F) := by
  obtain ⟨J,hi,hs,hm,he⟩ := compressed hc hw.margin t
  have hj := stationary_tree hk hc hi he
  refine ⟨J,hj,hi,hs,realization hc hμ hw hi hm he,fun F => ?_⟩
  rw [whole hh hk]
  exact Finset.sum_congr rfl fun _ _ => posterior_tree hk hc hi he hj _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
