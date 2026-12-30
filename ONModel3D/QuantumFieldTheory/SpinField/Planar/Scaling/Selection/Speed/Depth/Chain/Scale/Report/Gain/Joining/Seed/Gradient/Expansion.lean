module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Gradient.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Gradient
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator

/-! The finite trial field has exactly the desired translated derivatives through layer 3L. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Seed

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (positive project fiber Hilbert)
open Recovery.Letter (Word)
open Meet.Restart
open Reflect (windowField)
open Reflect.Trial (Admissible payment)
open Real (exp log)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {f : ∀ t, Word A t → ℝ} {i : Site}
    {L M m n R N r k C₀ L₀ : ℕ} {c d D K κ η : ℝ}

open Reflect (slice)
open Meet.Correction (expand_apply)
open Meet.Reading (Tests)

variable [Nonempty A]

theorem expansion (hh : Homogeneous p) (f : ∀ t, Word A t → ℝ)
    (hw : n+3*L ≤ R) :
    field p f L n R = ∑ r ∈ range (3*L+1), ∑ u ∈ box n, atom hh f r u := by
  have he : (windowField f (3*L) n : Word A R → ℝ) =
      ∑ r ∈ range (3*L+1), ∑ u ∈ box n, fun x : Word A R => f r (slice u r x) := by
    funext x
    simp only [windowField,Reflect.partialField,Finset.sum_apply]
    exact sum_comm
  rw [field,he,← expand_apply,map_sum]
  refine sum_congr rfl fun r hr => ?_
  rw [map_sum]
  refine sum_congr rfl fun u hu => ?_
  have h₁ : r ≤ 3*L := Nat.lt_succ_iff.mp (mem_range.mp hr)
  have hs : StatisticalMechanics.move u (box r) ⊆ box R :=
    fun _ hx => Critical.Cut.box_subset (by omega : n+r ≤ R) (translated_box_mem hu hx)
  rw [expand_apply,atom,Layer.translate_expand,Tests.expand_refine _ hs]
  exact congrArg ((Hilbert.tests p).expand (box R)) (funext fun x =>
    congrArg (f r) (Reflect.slice_energy_word hs x))

theorem touches (hh : Homogeneous p) (f : ∀ t, Word A t → ℝ)
    (hi : i ∈ box m) (hw : n+3*L ≤ R) (hn : m+3*L ≤ n) :
    Layer.difference p i (field p f L n R) =
      Layer.difference p i (∑ r ∈ range (3*L+1), touch hh f m r) := by
  rw [expansion hh f hw,map_sum,map_sum]
  refine sum_congr rfl fun r hr => ?_
  rw [touch,packet,map_sum,map_sum]
  have h₁ := Nat.lt_succ_iff.mp (mem_range.mp hr)
  exact (sum_subset (Critical.Cut.box_subset (by omega : m+r ≤ n))
    (fun u _ hu => atom_difference hh f hi hu)).symm

end Seed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
