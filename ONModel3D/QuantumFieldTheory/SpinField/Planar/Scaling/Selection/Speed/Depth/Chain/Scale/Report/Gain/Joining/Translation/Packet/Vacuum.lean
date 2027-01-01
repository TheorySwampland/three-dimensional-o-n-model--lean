module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Atom

/-! Remove the terminal normalization assumption by computing the empty vacuum component at every layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

open Vacuum (hits edges)
open Shield.Frontier.Letter (Attached)
variable {j k p : ℕ} {V : Finset (Finset Site)} {X : Finset Site}

open Vacuum (pieces)
variable {ℓ n : ℕ} {U U' : ℕ → Finset Site}


variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {Z : Tilt A} {t : ℂ} {B c v : ℝ} {R : Register Site} {x : Tower Z t H m n ℓ c}

variable {w : Payments} {F : Record}

open Metric
open Reflect.Readout (Reads)
open Attach (Launch starts)
variable {f : Test A} {W : Finset Site} {s : ℝ}

variable {N : ℕ} {a : ℝ} {cost : Finset Site → ℝ}

theorem Transfer.empty {g h : Reading} (ht : Transfer m H S P g h) : h ∅ = g ∅ := by
  have he := ht ∅ (empty_packet H P)
  let z : Choice m H S ∅ := fun i => (notMem_empty _ i.property).elim
  have hu (i : Choice m H S ∅) : i = z := funext fun a => (notMem_empty _ a.property).elim
  have ha : assemble z = ∅ := by
    ext
    simp only [mem_assemble,notMem_empty,iff_false]
    rintro ⟨i,_⟩
    exact notMem_empty _ i.property
  rw [sum_eq_single_of_mem z (mem_univ _) (fun i _ h => (h (hu i)).elim),ha] at he
  exact he.symm

theorem unmarked_empty [MeasurableSingletonClass A] (Z : Tilt A) (t : ℂ) : unmarked Z t ∅ = 1 := by
  have hh := Z.partition_zero
  rw [Vacuum.start] at hh
  have he : ∀ i, Vacuum.initial Z 0 i = 0 := by
    intro i
    funext x
    simp [Vacuum.initial,Z.zero]
  rw [unmarked,show support ∅ = ∅ by simp [support],prod_empty]
  simpa only [Vacuum.single_eq,he,add_zero,prod_const_one] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
