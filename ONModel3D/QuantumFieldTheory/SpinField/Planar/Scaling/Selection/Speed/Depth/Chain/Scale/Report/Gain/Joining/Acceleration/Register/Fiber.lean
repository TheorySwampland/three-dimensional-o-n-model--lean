module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Cluster
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A finite list of all input packets of fixed total size through
a designated parent. The exponential bound counts each union of
fine sites once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register

open Finset
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open scoped Classical

variable {X Y Z : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E : Finset (Finset Site)}

open Precision.Count (neighbors site one_le_constant)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

def region (m : ℕ) (H : ℝ) (y : Site) (n : ℕ) :=
  neighbors ((m:ℝ)+n*span m H) (Block.center 0 m y)

def fiber (m : ℕ) (H : ℝ) (y : Site) (n : ℕ) :=
  (region m H y n).powerset.powerset.filter
    (fun D => Cluster m H D ∧ y ∈ output m D ∧ size D = n)

theorem Cluster.bounded (h : Cluster m H D) (hy : y ∈ output m D) :
    support D ⊆ region m H y (size D) := by
  obtain ⟨a,ha,hc⟩ := h.1.root hy
  have hH := h.1.nonneg (mem_output.mp hy).choose_spec.1
  intro x hx
  have hd := h.input.diam (hH.trans (span_le hH m)) hx ha
  rw [h.1.support_card] at hd
  let z := Block.center 0 m y
  have hh : ‖x-z‖ ≤ (m:ℝ)+size D*span m H := by
    rw [← dist_eq_norm,add_comm]
    exact (dist_triangle _ a _).trans (add_le_add (by rw [dist_eq_norm]; exact hd)
      (Block.tile_dist hc))
  exact mem_image.mpr ⟨x-z,Critical.mem_box_norm.mpr (hh.trans (Nat.le_ceil _)),sub_add_cancel _ _⟩

theorem mem_fiber : D ∈ fiber m H y n ↔ Cluster m H D ∧ y ∈ output m D ∧ size D = n := by
  refine ⟨fun h => (mem_filter.mp h).2,fun hh => mem_filter.mpr ⟨?_,hh⟩⟩
  rw [← hh.2.2]
  exact mem_powerset.mpr fun X hX => mem_powerset.mpr
    ((subset_support hX).trans (hh.1.bounded hh.2.1))

def constant (m : ℕ) (H : ℝ) := ((box m).card:ℝ)*Precision.Count.constant (span m H)

theorem box_one (m : ℕ) : 1 ≤ ((box m).card:ℝ) := by
  rw [box_card]
  exact_mod_cast one_le_pow₀ (Nat.le_add_left 1 (2*m))

theorem constant_one (m : ℕ) (H : ℝ) : 1 ≤ constant m H :=
  one_le_mul_of_one_le_of_one_le (box_one m) (one_le_constant _)

theorem rooted {S : Finset (Finset (Finset Site))}
    (h : ∀ D ∈ S, Cluster m H D ∧ x ∈ support D ∧ size D = n) :
    (S.card:ℝ) ≤ Precision.Count.constant (span m H)^n := by
  have he : Set.InjOn support (S : Set (Finset (Finset Site))) := by
    intro D hD E hE hh
    exact (h _ hD).1.1.unique (h _ hE).1.1 hh
  rw [← card_image_of_injOn he]
  apply site (x := x)
  intro X hX
  obtain ⟨D,hD,rfl⟩ := mem_image.mp hX
  obtain ⟨hc,hx,hn⟩ := h D hD
  exact ⟨hx,hc.input,hc.1.support_card.trans hn⟩

theorem fiber_card (m : ℕ) (H : ℝ) (y : Site) (n : ℕ) :
    ((fiber m H y n).card:ℝ) ≤ constant m H ^ n := by
  let S := fiber m H y n
  by_cases hs : S.Nonempty
  · obtain ⟨D,hD⟩ := hs
    obtain ⟨hc,hy,he⟩ := mem_fiber.mp hD
    have hn : n ≠ 0 := (hc.1.support_card.trans he) ▸ (card_pos.mpr hc.input.1).ne'
    let A := fun x => S.filter (fun D => x ∈ support D)
    let T := Block.tile 0 m y
    have hA (x : Site) : ((A x).card:ℝ) ≤ Precision.Count.constant (span m H)^n := by
      apply rooted (x := x)
      intro E hE
      obtain ⟨hE,hx⟩ := mem_filter.mp hE
      obtain ⟨he,_,hn⟩ := mem_fiber.mp hE
      exact ⟨he,hx,hn⟩
    have ht : T.card = (box m).card := by
      unfold T
      rw [Block.tile,StatisticalMechanics.move,card_map]
    have hu : S ⊆ T.biUnion A := by
      intro E hE
      obtain ⟨he,hy,_⟩ := mem_fiber.mp hE
      obtain ⟨x,hx,ht⟩ := he.1.root hy
      exact mem_biUnion.mpr ⟨x,ht,mem_filter.mpr ⟨hE,hx⟩⟩
    have hv := (card_le_card hu).trans card_biUnion_le
    refine (Nat.cast_le (α := ℝ) |>.mpr hv).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum (fun x (_ : x ∈ T) => hA x)).trans ?_
    rw [sum_const,nsmul_eq_mul,ht,constant,mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (box_one m) hn)
      (pow_nonneg (zero_le_one.trans (one_le_constant _)) _)
  rw [show fiber m H y n = ∅ from not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero]
  exact pow_nonneg (zero_le_one.trans (constant_one _ _)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register
end
