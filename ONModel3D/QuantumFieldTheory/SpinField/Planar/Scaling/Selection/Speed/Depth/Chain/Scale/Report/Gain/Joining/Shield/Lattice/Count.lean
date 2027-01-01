module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Queries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Counting only the top epochs gives a bound independent of the
unpriced tail and the volume. The ledger width is also independent
of the unpriced depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Layer (Issue)
open Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {m n ℓ N R : ℕ} {L : Layout m}
    {i j : L.Index} {a b : ℕ}

open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Stress.Fixed.Construction.Mesh.Root.Block (tile index index_mem mem_tile center)
open Frontier.Letter.Physical (daughter Descends mem_below)
open Layer (Below)
variable {x y z : Site} {r : ℝ} {o : Space}
    {d : ℕ} {t : ↥L.nodes}

open Layer (Sensor Spot Pixel)
variable {σ : Sensor L} {v : ℕ} {p : Issue L n}

open Layer.Sensor (pins children)
open Layer (Room)
open Layer.Spot (Fits)
variable {mask : Issue L n → Prop}
    {u w : Query L n ℓ N v R o}

variable {r₀ k m₀ : ℕ} {α δ β : ℝ}
    {D : Frontier.Layout (Query L n ℓ N v R o)}

namespace Scene

open March (Zone Inside Legal Closed)
open Layer.Spot (panel station)

variable {g : Scene L ℓ N v R o σ}
    {Z : Zone (g.mesh mask).balls} {hs : Sweep.State (Query L n ℓ N v R o)}
    {l : ℝ} {c : L.Index → Space}

def countAt (m n R v j : ℕ) :=
  Archive.fee (((reach v R+1)*(width m:ℝ)^j)⁻¹) 256 * (n+1)

def dueAt (n R m₀ : ℕ) :=
  let k := ranks n R
  let fee := Archive.fee (1/span R k m₀) (ratio k (R^2) m₀)
  fee * (⌈Mesh.capacity R k (2*m₀)⌉₊+2) + 2*fee

theorem width_eq (g : Scene L ℓ N v R o σ) (c : Choice R (ranks n R) m₀ α δ β)
    (mask : Issue L n → Prop) (pivot last : ℕ) :
    (course (folder c g.positive g.raised mask) pivot last).width = dueAt n R m₀ := rfl

theorem Order.count {j : ℕ} (h : g.Order mask D) (hp : D.pivot ≤ j)
    (I : Finset (Query L n ℓ N v R o)) :
    (I.filter fun u => D.level u < D.pivot).card ≤ countAt m n R v j := by
  let S := I.filter fun u => D.level u < D.pivot
  let F : Query L n ℓ N v R o → L.Index := fun u => source u.val
  let A := directory L ℓ N g.positive
  have hr : 0 < reach v R + 1 := by unfold reach; positivity
  have hw : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos _)
  have bound : (S.image F).card ≤ Archive.fee (((reach v R+1)*(width m:ℝ)^j)⁻¹) 256 := by
    refine A.bound (z := o) (by positivity) le_rfl hr _ ?_
    intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    have hl := (mem_filter.mp hu).2
    rw [h.rank,epoch] at hl
    have hs : N ≤ L.level (F u)+j := by unfold F; omega
    have he := (size_strict (ℓ := ℓ) (N := N) g.positive).monotone hs
    rw [size_later,size_self] at he
    have hh : size m ℓ N (L.level (F u)) ≤ 1 := g.small u.property.1
    change _ ≤ size m ℓ N (L.level (F u)) ∧ size m ℓ N (L.level (F u)) ≤ _ ∧
      dist o (point L ℓ N (F u)) ≤ 60*(reach v R+1) + size m ℓ N (L.level (F u))
    have hx : 0 ≤ reach v R := by unfold reach; positivity
    refine ⟨?_,by linarith only [hh,hx],?_⟩
    · rw [inv_mul_le_iff₀ (by positivity),mul_assoc,mul_comm ((width m:ℝ)^j)]
      exact le_mul_of_one_le_right hr.le he
    have hd : dist o (point L ℓ N (F u)) ≤ reach v R := g.covered u.property
    linarith only [hd,hx,size_pos m ℓ N (L.level (F u))]
  let f : ↥S → ↥(S.image F) × Fin (n+1) := fun u =>
    (⟨F u.val,mem_image_of_mem _ u.property⟩,⟨serial u.val.val,Nat.lt_succ_of_le (serial_le _)⟩)
  have hf : Function.Injective f := by
    intro u w he
    exact Subtype.ext (Subtype.ext (determined (congrArg Subtype.val (congrArg Prod.fst he))
      (congrArg Fin.val (congrArg Prod.snd he))))
  have hu := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_fin] at hu
  exact hu.trans (Nat.mul_le_mul_right _ bound)

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
