module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Canvas
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Invoice
import Mathlib.Tactic.Ring

/-! A local two-way choice for each component. The empty support is never an atom,
so it can record the choice in the label and is removed before evaluating any graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Draw

open Reference Finset Atlas Translation.Vacuum Geometry
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {hb : 0 < b}
    {u j : Cluster (n*b)}

variable {m : ℕ}

def mark (m : ℕ) : Object (Cell m) := .inl ∅

def stamp (u : Cluster m) : Cluster m := insert (mark m) u

def payload (u : Cluster m) : Cluster m := u.erase (mark m)

def side (u : Cluster m) : Bool := decide (mark m ∈ u)

theorem absent (hu : u ∈ source n b A ha) : mark (n*b) ∉ u := by
  intro h
  have hv := mem_powerset.mp (mem_filter.mp hu).1 h
  exact (active_connected ∅ (inl_mem_disjSum.mp hv)).1.ne_empty rfl

theorem different (hu : u ∈ source n b A ha) : u ≠ stamp u :=
  fun h => absent hu (h.symm ▸ (show mark (n*b) ∈ stamp u from mem_insert_self ..))

theorem plain (hu : u ∈ source n b A ha) : payload u = u :=
  erase_eq_of_notMem (absent hu)

theorem strip (hu : u ∈ source n b A ha) : payload (stamp u) = u :=
  erase_insert (absent hu)

theorem plain_side (hu : u ∈ source n b A ha) : side u = false :=
  decide_eq_false (absent hu)

theorem stamp_side (u : Cluster m) : side (stamp u) = true :=
  decide_eq_true (mem_insert_self ..)

def domain (n b : ℕ) (ha : 0 ≤ A) : Finset (Cluster (n*b)) :=
  univ.filter fun j => payload j ∈ source n b A ha

theorem member : j ∈ domain n b ha ↔ payload j ∈ source n b A ha :=
  by simp only [domain,mem_filter,mem_univ,true_and]

private theorem in_fiber {X Y : Type} (s : Finset X) (f : X → Y) (y : Y) (x : X) :
    x ∈ fiber s f y ↔ x ∈ s ∧ f x = y := by rw [fiber,mem_filter]

theorem options (hu : u ∈ source n b A ha) :
    fiber (domain n b ha) payload u = {u,stamp u} := by
  ext t
  rw [in_fiber,member,mem_insert,mem_singleton]
  constructor
  · rintro ⟨_,rfl⟩
    by_cases ht : mark (n*b) ∈ t
    · exact Or.inr (insert_erase ht).symm
    exact Or.inl (erase_eq_of_notMem ht).symm
  rintro (rfl|rfl)
  · exact ⟨(plain hu).symm ▸ hu,plain hu⟩
  exact ⟨(strip hu).symm ▸ hu,strip hu⟩

variable (a : Bool → Anchor (n*b)) (hb : 0 < b)

def site (j : Cluster (n*b)) := seat (a (side j)) hb (payload j)

def labels (ha : 0 ≤ A) : Labels n b ha hb (Cluster (n*b)) where
  domain := domain n b ha
  label := payload
  site := site a hb
  inside _ h := member.mp h
  move _ _ := seat_move _ _ _

variable {C D R : ℝ} {k : ℕ}

def fee {m : ℕ} (C D : ℝ) (j : Cluster m) := (2:ℝ)⁻¹ * share C D (payload j)

theorem nonnegative (C D : ℝ) (j : Cluster (n*b)) : 0 ≤ fee C D j :=
  mul_nonneg (inv_nonneg.mpr two_pos.le) (Real.exp_pos _).le

theorem paid (h : Price n b ha hb k C D) (hu : u ∈ source n b A ha) :
    ∑ j ∈ fiber (labels a hb ha).domain (labels a hb ha).label u,
      fee C D j * Real.exp ((4*(k:ℝ)+2)*((labels a hb ha).site j).card) ≤
      Real.exp ((∑ i ∈ u, Fusion.degree (rate k) i : ℕ):ℝ) := by
  refine h.allocate (labels a hb ha) (fun j _ => nonnegative C D j) hu ?_
  change ∑ j ∈ fiber (domain n b ha) payload u, fee C D j ≤ share C D u
  have hd : u ∉ ({stamp u} : Finset (Cluster (n*b))) := by
    rw [mem_singleton]
    exact different hu
  rw [options hu,sum_insert hd,sum_singleton,
    fee,fee,plain hu,strip hu]
  exact le_of_eq (by ring)

def invoice (hn : 0 < n) (hb' : 3 ≤ b) (hA : 16 ≤ A)
    (h : Price n b ha hb k C D) {B E Y : ℝ}
    (hc : Capacity n b A B E Y (multiplier D R)) :=
  (labels a hb ha).sizing hn hb' hA hc (rate k) (fee C D) (4*(k:ℝ))
    (fun _ hu => paid a hb h hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Draw
end
