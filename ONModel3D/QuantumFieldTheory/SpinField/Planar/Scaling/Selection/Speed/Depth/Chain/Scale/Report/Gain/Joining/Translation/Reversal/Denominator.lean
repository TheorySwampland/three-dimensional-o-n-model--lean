module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Pressure

/-! Restore the physical denominator from the final packet table and the full product of intermediate hard-core partitions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


open Vacuum (pieces distant)
open Translation.Packet (Reading labels packets mem_packets total value)
open Stress.Fixed.Construction.Mesh.Root
open Shield.Frontier.Letter (Mesh Register)
open Precision.Count (Connected)
open scoped Classical Topology
open Real (exp)
open Filter Metric

variable {m j n N ℓ k p : ℕ} {H r u δ s B c v : ℝ} {t : ℂ}
    {U U' : ℕ → Finset Site} {M X W : Finset Site}
    {D S P V : Finset (Finset Site)} {z b : Reading}
    {q q' : ℂ → Reading} {w : ℕ → Finset Site → ℂ}
    {R : Register Site}

open Translation.Packet (grid seedRegister firstRegister remaining)
open Attach (starts)
open Reflect.Readout (Reads)
variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {Z : Tilt A} {F : Test A} {g f : Finset Site → ℂ}

theorem product_layers (geo : Geometry m H r u δ) (h : Legal m H U N z t)
    (hp : ∀ j < N, (U (j+1)).image (Block.index 0 m) ⊆ U (j+2)) :
    partition m H U z t 0 = (∏ j ∈ range N, scalar m H U z t j) * partition m H U z t N := by
  induction N with
  | zero => rw [range_zero,prod_empty,one_mul]
  | succ n ih =>
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)) (fun i hi => hp i (Nat.lt_succ_of_lt hi)),
      split_layer geo h (Nat.lt_succ_self n) (hp n (Nat.lt_succ_self n)),prod_range_succ,mul_assoc]

omit [MeasurableSingletonClass A] in
theorem Input.product (h : Input Z F t g f) (geo : Geometry m H r u δ)
    (hp : Packet.Plain m H U N Z) (hl : Legal m H U N (read g) t) :
    Z.partition t = (∏ j ∈ range N, scalar m H U (read g) t j) * partition m H U (read g) t N := by
  rw [← product_layers geo hl (fun i hi => hp.parents _ (Nat.succ_pos i) (by omega)),
    h.partition_eq geo.positive.le,partition,labels,rise,hp.start]

omit [MeasurableSingletonClass A] in
theorem Input.log_product (h : Input Z F t g f) (geo : Geometry m H r u δ)
    (hp : Packet.Plain m H U N Z) (hl : Legal m H U N (read g) t)
    (L : ℕ → ℂ) (he : ∀ j < N, scalar m H U (read g) t j = Complex.exp (L j)) :
    Z.partition t = Complex.exp (∑ j ∈ range N, L j) * partition m H U (read g) t N := by
  rw [h.product geo hp hl,Complex.exp_sum]
  exact congrArg (· * _) (prod_congr rfl fun j hj => he j (mem_range.mp hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
