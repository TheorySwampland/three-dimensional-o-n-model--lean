module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Location
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Launch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Common
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Single-site roots and links in the microscopic launch depend only on local cell distances. -/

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

variable {A : Type} [MeasurableSpace A] {U U' : Tilt A} {V Z : Finset Site}
    {R : Register Site} {x y : Site} {j k : ℕ} {B : ℝ}

theorem grid_hit (hH : 0 ≤ H) :
    x ∈ (grid Z hH).hits Z (fun i => {i}) M ↔ x ∈ Z ∧ ∃ y ∈ M, ‖x-y‖ ≤ H := by
  have hs : ∀ i ∈ Z, ({i}:Finset Site) ⊆ (grid Z hH).cells :=
    fun _ hi => singleton_subset_iff.mpr hi
  rw [← Attach.mesh_hits hs,grid_contact,Vacuum.hits,mem_filter,contact_iff hH]
  simp only [mem_singleton,exists_eq_left]

theorem grid_link (hH : 0 ≤ H) :
    x ∈ (grid Z hH).neighbors Z (fun i => {i}) y ↔ x ∈ Z ∧ ‖x-y‖ ≤ H := by
  rw [Mesh.neighbors,grid_hit]
  simp only [mem_singleton,exists_eq_left]

def near (H : ℝ) (M : Finset Site) (j : ℕ) : Set Site :=
  {x | ∃ y ∈ M, ‖x-y‖ ≤ (j+1:ℝ)*H}

theorem near_mono (hH : 0 ≤ H) (M : Finset Site) : Monotone (near H M) := by
  rintro i j hij _ ⟨y,hy,he⟩
  exact ⟨y,hy,he.trans (mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr hij) le_rfl) hH)⟩

theorem near_first (hH : 0 ≤ H) (Z M : Finset Site) :
    (↑((grid Z hH).hits Z (fun i => {i}) M) : Set Site) ⊆ near H M 0 := by
  intro x hx
  obtain ⟨y,hy,hh⟩ := ((grid_hit hH).mp hx).2
  exact ⟨y,hy,by simpa using hh⟩

theorem near_next (hH : 0 ≤ H) (Z : Finset Site) (hx : x ∈ near H M j) :
    (↑((grid Z hH).neighbors Z (fun i => {i}) x) : Set Site) ⊆ near H M (j+1) := by
  obtain ⟨z,hz,he⟩ := hx
  intro y hy
  refine ⟨z,hz,(norm_sub_le_norm_sub_add_norm_sub y x z).trans ?_⟩
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ H]
  exact add_le_add ((grid_link hH).mp hy).2 he

theorem near_norm (hx : x ∈ near H M k) (hm : inside M B) (hb : (k+1:ℝ)*H ≤ B) :
    ‖x‖ ≤ 2*B := by
  obtain ⟨y,hy,he⟩ := hx
  linarith only [norm_le_norm_sub_add x y,he,hm y hy,hb]

theorem first_near (hH : 0 ≤ H) (h : V ∈ Attach.starts (grid Z hH) R Z) (hk : V.card ≤ k) :
    (↑V : Set Site) ⊆ near H (R.current 0) k :=
  Attach.reachable (mem_filter.mp h).2 _ (near_mono hH _) (near_first hH _ _)
    (fun _ _ _ hi => near_next hH _ hi) (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
