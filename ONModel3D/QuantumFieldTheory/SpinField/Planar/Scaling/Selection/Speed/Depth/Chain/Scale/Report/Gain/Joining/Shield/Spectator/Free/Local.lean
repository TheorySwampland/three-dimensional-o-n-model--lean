module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Estimate

/-! The replacement bound is linear in the magnetic polynomial and multiplicative across disjoint physical regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Network Finset
open Equator.Rigid (normalizedKernel normalizedLaw axialUnit Measured)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable)
open Recovery.Strong.Exterior (Cylinder)
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid endpoints marks)
open Mobius (Table Ball)
open Mobius.Table (Clean Moved Mesh Priced Kit tree kids extent)
open scoped Topology Classical

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {hν : IsFreeBoundaryState betaChi ν} {A B Δ D H q : ℝ} {s : Shape} {x : Data s}
    {κ : Type} [Fintype κ] {k : Kit κ} {O : Set (Point 2)}

variable {T W : Table} {U V : Set (Point 2)} {M N : ℝ}

namespace Replaced

theorem mono (h : Replaced hν S p Q T U M) (hu : U ⊆ V) (hm : M ≤ N) :
    Replaced hν S p Q T V N :=
  fun m => (h m).mono fun _ hi => hi.mono (Set.preimage_mono hu) hm

theorem add (h : Replaced hν S p Q T U M) (g : Replaced hν S p Q W U N) :
    Replaced hν S p Q (T + W) U (M + N) := by
  intro m
  filter_upwards [h m,g m] with i hi hj
  obtain ⟨Y,hY,hb⟩ := hi
  obtain ⟨Z,hZ,hc⟩ := hj
  rw [Mesh.read,Table.sample_add]
  exact ⟨_,hY.add hZ,fun σ => (abs_add_le (Y σ) (Z σ)).trans (add_le_add (hb σ) (hc σ))⟩

theorem smul (h : Replaced hν S p Q T U M) (a : ℝ) :
    Replaced hν S p Q (a • T) U (|a| * M) := by
  intro m
  filter_upwards [h m] with i hi
  rw [Mesh.read,Table.sample_smul]
  exact hi.smul _

theorem sub (h : Replaced hν S p Q T U M) (g : Replaced hν S p Q W U N) :
    Replaced hν S p Q (T - W) U (M + N) := by
  simpa only [neg_one_smul,sub_eq_add_neg,abs_neg,abs_one,one_mul] using h.add (g.smul (-1))

theorem zero : Replaced hν S p Q 0 U 0 := by
  intro m
  refine .of_forall fun i => ?_
  rw [Mesh.read,Table.sample_zero]
  exact ⟨0,.refl (.of_continuous continuous_const) (fun _ _ _ => rfl),fun _ => abs_zero.le⟩

theorem one : Replaced hν S p Q 1 U 1 := by
  intro m
  refine .of_forall fun i => ?_
  have he : m.read hν 1 i = 1 := funext fun _ => map_one (MvPolynomial.eval _)
  rw [he]
  exact ⟨1,.refl (.of_continuous continuous_const) (fun _ _ _ => rfl),fun _ => abs_one.le⟩

theorem mul (h : Replaced hν S p Q T U M) (g : Replaced hν S p Q W V N)
    (hd : Disjoint U V) : Replaced hν S p Q (T * W) (U ∪ V) (M*N) := by
  intro m
  filter_upwards [h m,g m] with i hi hj
  obtain ⟨Y,hY,hb⟩ := hi
  obtain ⟨Z,hZ,hc⟩ := hj
  rw [Mesh.read,Table.sample_mul,Set.preimage_union]
  refine ⟨_,hY.mul hZ (hd.preimage _),fun σ => ?_⟩
  rw [Pi.mul_apply,abs_mul]
  exact mul_le_mul (hb σ) (hc σ) (abs_nonneg _) ((abs_nonneg _).trans (hb σ))

variable {ι : Type} {F : ι → Table} {C : ι → ℝ}

theorem sum (I : Finset ι) (h : ∀ i ∈ I, Replaced hν S p Q (F i) U (C i)) :
    Replaced hν S p Q (∑ i ∈ I, F i) U (∑ i ∈ I, C i) := by
  induction I using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact zero
  | @insert i I hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod (I : Finset ι) {V : ι → Set (Point 2)}
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (V i) (V j))
    (h : ∀ i ∈ I, Replaced hν S p Q (F i) (V i) (C i)) :
    Replaced hν S p Q (∏ i ∈ I, F i) (⋃ i ∈ I, V i) (∏ i ∈ I, C i) := by
  induction I using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty]; exact one
  | @insert i I hi ih =>
    rw [prod_insert hi,prod_insert hi,Finset.set_biUnion_insert]
    refine (h i (mem_insert_self ..)).mul (ih
      (fun j hj k hk => hd j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
      (fun j hj => h j (mem_insert_of_mem hj))) ?_
    exact Set.disjoint_iUnion₂_right.mpr fun j hj =>
      hd i (mem_insert_self ..) j (mem_insert_of_mem hj) (ne_of_mem_of_not_mem hj hi).symm

end Replaced

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
