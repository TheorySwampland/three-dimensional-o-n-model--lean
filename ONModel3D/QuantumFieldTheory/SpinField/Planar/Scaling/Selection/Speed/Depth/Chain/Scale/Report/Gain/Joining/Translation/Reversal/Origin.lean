module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Collapse

/-! Group the first reversed table by all activated cells attached to the fixed observation, leaving all other packets disjoint from the reserved sites. -/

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

def read (f : Finset Site → ℂ) : Reading := fun D => f (support D)

def inserted (f : Finset Site → ℂ) (W : Finset Site) : Reading :=
  fun D => f (W ∪ support D)

theorem all (hH : 0 ≤ H) (t : ℂ) (X : Finset Site) (f : Finset Site → ℂ) :
    evaluate t f X = Packet.total H (pieces (lattice H) X) (Packet.restore t (read f)) := by
  have ht : table H (read f) = f := funext fun Y => by rw [table,read,support_split]
  exact (congrArg (fun h => evaluate t h X) ht.symm).trans (aggregate hH t X (read f)).symm

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem organize (hH : 0 ≤ H) (Z : Tilt A) (R : Register Site) (t : ℂ) (f : Finset Site → ℂ) :
    evaluate t f Z.zone = ∑ W ∈ starts (grid Z.zone hH) R Z.zone,
      t^W.card * Packet.total H (remaining Z hH R W) (Packet.restore t (inserted f W)) := by
  let G := grid Z.zone hH
  rw [evaluate,Joining.Precision.Partition.regroup (G.neighbors Z.zone (fun i => {i}))
    (G.hits Z.zone (fun i => {i}) (R.current 0))]
  refine sum_congr rfl fun W _ => ?_
  have he := all hH t (Attach.remote Z G (R.current 0) W) (fun Y => f (W ∪ Y))
  rw [show Packet.total H (remaining Z hH R W) (Packet.restore t (inserted f W)) =
    evaluate t (fun Y => f (W ∪ Y)) (Attach.remote Z G (R.current 0) W) from he.symm,
    evaluate,mul_sum]
  refine sum_congr rfl fun Y hy => ?_
  have hd : Disjoint W Y := Joining.Precision.Partition.free_disjoint (mem_powerset.mp hy)
  rw [smul_eq_mul,smul_eq_mul,← mul_assoc,← pow_add,← card_union_of_disjoint hd]
  apply congrArg (fun Q : Finset Site => t^Q.card * f Q)
  ext
  simp only [mem_union]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
