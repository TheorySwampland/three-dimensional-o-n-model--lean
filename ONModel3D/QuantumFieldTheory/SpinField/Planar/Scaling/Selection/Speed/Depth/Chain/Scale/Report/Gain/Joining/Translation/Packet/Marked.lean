module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Separate

/-! Select the connected groups meeting the mark before grouping the exterior, preserving the full family of exterior coefficients. -/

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

open Shield.Frontier.Letter (Attached)
open Vacuum (edges hits)
open Precision.Count (Connected)

def attached (m : ℕ) (H : ℝ) (S : Finset (Finset Site)) (M : Finset Site) :=
  S.powerset.filter (Attached (edges (lattice H) (title m) S) (hits (lattice H) (title m) S M))

variable {V W : Finset (Finset Site)}

theorem union_iff (g : Geometry m H r u δ) (h : available (lattice H) (title m) S M ⊆ D)
    (hw : W ⊆ available (lattice H) (title m) S (M ∪ output m V)) :
    V ∪ W ∈ packets H D ↔ V ∈ packets H D ∧ Acceleration.Register.Packet H W := by
  rw [mem_packets,mem_packets]
  constructor
  · rintro ⟨hs,hp⟩
    exact ⟨⟨subset_union_left.trans hs,hp.mono subset_union_left⟩,hp.mono subset_union_right⟩
  rintro ⟨⟨hs,hv⟩,hw'⟩
  have h₁ := available_iff.mp hw
  have h₂ : W ⊆ available (lattice H) (title m) S M :=
    available_iff.mpr ⟨h₁.1,h₁.2.restrict Subset.rfl subset_union_left⟩
  exact ⟨union_subset hs (h₂.trans h),packet_union g hv hw' (apart_output hw)⟩

variable {E : Type*} [AddCommMonoid E]

theorem regroup_attached (m : ℕ) (H : ℝ) (S : Finset (Finset Site)) (M : Finset Site)
    (f : Finset (Finset Site) → E) :
    (∑ T ∈ S.powerset, f T) = ∑ V ∈ attached m H S M,
      ∑ W ∈ (exteriorSet m H S M V).powerset, f (V ∪ W) := by
  rw [Joining.Precision.Partition.regroup
    (edges (lattice H) (title m) S) (hits (lattice H) (title m) S M)]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg f ?_
  ext
  simp only [mem_union]

theorem marked (g : Geometry m H r u δ) (hs : ∀ X ∈ S, Connected H X)
    (hp : Includes m H S P) (hd : D ⊆ S) (h : available (lattice H) (title m) S M ⊆ D)
    (f : Finset (Finset Site) → E) :
    (∑ D' ∈ packets H D, f D') = ∑ V ∈ attached m H S M, if V ∈ packets H D then
      ∑ T ∈ (blocks (lattice H)).families (distant (lattice H) P (M ∪ output m V)),
        ∑ c : Choice m H S T, f (V ∪ assemble c) else 0 := by
  have he : packets H D = S.powerset.filter (· ∈ packets H D) := by
    ext T
    rw [mem_filter,mem_powerset]
    exact ⟨fun ht => ⟨(mem_packets.mp ht).1.trans hd,ht⟩,And.right⟩
  conv_lhs => rw [he,sum_filter]
  rw [regroup_attached m H S M]
  refine sum_congr rfl fun V _ => ?_
  rw [exterior_set hs]
  by_cases hv : V ∈ packets H D
  · rw [ite_eq_left hv,← exterior g hp _ (fun W => f (V ∪ W))]
    conv_rhs => rw [packets,sum_filter]
    refine sum_congr rfl fun W hw => ?_
    have he' := union_iff (V := V) g h (mem_powerset.mp hw)
    simp only [he',hv,true_and]
  rw [ite_eq_right hv]
  refine sum_eq_zero fun W hw => ?_
  exact ite_eq_right fun he => hv ((union_iff g h (mem_powerset.mp hw)).mp he).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
