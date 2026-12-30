module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Valuation.Charge

/-! Pull a finite list of cells back to a finer list. The strip
operator, its three-coordinate product, the edge normalization and
the four-term charge all commute with the pullback. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Refinement

open Finset
open Refined.Valuation

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
    {U A B S T : Finset ι} {p : Grid ι} {π : κ → ι} {f : Finset ι → ℝ} {g : Finset κ → ℝ}

def pull (π : κ → ι) (S : Finset ι) := univ.filter fun j => π j ∈ S

omit [DecidableEq κ] [Fintype ι] in
theorem mem_pull {j : κ} : j ∈ pull π S ↔ π j ∈ S := by simp [pull]

omit [Fintype ι] in
theorem pull_union (π : κ → ι) (S T : Finset ι) : pull π (S ∪ T) = pull π S ∪ pull π T := by
  ext j
  simp only [mem_pull,mem_union]

theorem pull_compl (π : κ → ι) (S : Finset ι) : pull π Sᶜ = (pull π S)ᶜ := by
  ext j
  simp only [mem_pull,mem_compl]

omit [DecidableEq κ] [Fintype ι] in
theorem pull_empty (π : κ → ι) : pull π ∅ = ∅ := by
  ext j
  simp only [mem_pull,notMem_empty]

omit [DecidableEq κ] in
theorem pull_full (π : κ → ι) : pull π univ = univ := by
  ext j
  simp only [mem_pull,mem_univ]

omit [DecidableEq κ] [Fintype ι] in
theorem pull_disjoint (π : κ → ι) (h : Disjoint S T) : Disjoint (pull π S) (pull π T) :=
  disjoint_left.mpr fun _ hi hj => disjoint_left.mp h (mem_pull.mp hi) (mem_pull.mp hj)

def up (p : Strips ι) (π : κ → ι) : Strips κ :=
  ⟨p.last,p.label ∘ π,fun j => p.bounded (π j)⟩

def lift (p : Grid ι) (π : κ → ι) : Grid κ := ⟨up p.x π,up p.y π,up p.z π⟩

omit [DecidableEq κ] [Fintype ι] in
theorem pull_level (π : κ → ι) (p : Strips ι) (k : ℕ) (S : Finset ι) :
    pull π (p.level k S) = (up p π).level k (pull π S) := by
  ext j
  rw [Strips.level,Strips.level,mem_pull,mem_filter,mem_filter,mem_pull]
  rfl

omit [Fintype ι] in
theorem pull_two (π : κ → ι) (p : Strips ι) (k : ℕ) (S : Finset ι) :
    pull π (p.two k S) = (up p π).two k (pull π S) := by
  simp only [Strips.two,pull_union,pull_level]

omit [Fintype ι] in
theorem pull_strip (π : κ → ι) (p : Strips ι) (g : Finset κ → ℝ) :
    p.project (g ∘ pull π) = (up p π).project g ∘ pull π := by
  funext S
  simp only [Strips.project,Function.comp_apply,pull_two,pull_level]
  rfl

omit [Fintype ι] in
theorem pull_energy (π : κ → ι) (p : Grid ι) (g : Finset κ → ℝ) :
    p.energy (g ∘ pull π) = (lift p π).energy g ∘ pull π := by
  rw [Grid.energy,Grid.project,pull_strip,pull_strip,pull_strip]
  rfl

omit [Fintype ι] in
theorem pull_four (π : κ → ι) (g : Finset κ → ℝ) (U A B : Finset ι) :
    four (g ∘ pull π) U A B = four g (pull π U) (pull π A) (pull π B) := by
  simp only [four,Function.comp_apply,pull_union]

theorem pull_edge (π : κ → ι) (g : Finset κ → ℝ) (S : Finset ι) :
    edge (g ∘ pull π) S = edge g (pull π S) := by
  rw [edge,pull_four,pull_empty,pull_compl,edge]

theorem pull_corrected (π : κ → ι) (g r e : Finset κ → ℝ) :
    corrected (g ∘ pull π) (r ∘ pull π) (e ∘ pull π) = corrected g r e ∘ pull π := by
  funext S
  rw [corrected,show g ∘ pull π - r ∘ pull π = (g-r) ∘ pull π by rfl,pull_edge]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Refinement
