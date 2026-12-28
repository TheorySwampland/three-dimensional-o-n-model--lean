module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Thinning
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Basic
public import Mathlib.Data.Nat.Pairing

/-! Complete the magnetic plan on every candidate block. A tag
identifies both its block and its first failed level. The terminal
index contributes no tag. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset StatisticalMechanics Scale
open Trial.Magnetic (Tag)
open Trial.Relay (offset)
open Budget.Geometry (location)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N)

def tag (U : Finset Site) (ω : t.Ω U) (b : ↥(t.B U)) (i : ℕ) : Tag :=
  (Nat.pair (Fintype.equivFin ↥(t.B U) b).val i,offset (location t.r ω b) (t.length i),
    trialWeight ν t.r N t.α (step t.J) (t.height i))

def record (U : Finset Site) (ω : t.Ω U) (z : t.Stops U) (S : Finset ↥(t.B U)) : Finset Tag :=
  (S.filter fun b => (z b).val < t.f).image fun b => t.tag U ω b (z b).val

def complete (U : Finset Site) (ω : t.Ω U) (z : t.Stops U) : Finset Tag :=
  t.record U ω z univ

variable {U : Finset Site} {ω ω' : t.Ω U} {z : t.Stops U}
  {a b : ↥(t.B U)} {i j : ℕ} {S : Finset ↥(t.B U)} {q : Tag}

theorem tag_index (h : t.tag U ω a i = t.tag U ω' b j) : a = b ∧ i = j := by
  have he := Nat.pair_eq_pair.mp (congrArg Prod.fst h)
  exact ⟨(Fintype.equivFin _).injective (Fin.ext he.1),he.2⟩

theorem mem_record : q ∈ t.record U ω z S ↔
    ∃ b ∈ S, (z b).val < t.f ∧ t.tag U ω b (z b).val = q := by
  simp only [record,mem_image,mem_filter,and_assoc]

theorem mem_complete : q ∈ t.complete U ω z ↔
    ∃ b, (z b).val < t.f ∧ t.tag U ω b (z b).val = q := by
  simp only [complete,t.mem_record,mem_univ,true_and]

theorem tag_fresh (hb : b ∉ S) : t.tag U ω b i ∉ t.record U ω' z S := by
  intro h
  obtain ⟨a,ha,_,he⟩ := t.mem_record.mp h
  exact hb ((t.tag_index he).1 ▸ ha)

theorem complete_support {c : Site} {D J : Finset Site} (g : Gap c R D)
    (hw : 1/g.width ≤ N^t.β) (ω : t.Ω (t.U g J)) (z : t.Stops (t.U g J))
    (hq : q ∈ t.complete (t.U g J) ω z) : q.2.1 ⊆ t.W g J := by
  obtain ⟨b,hi,rfl⟩ := t.mem_complete.mp hq
  exact t.covers_all g hw hi ω b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
