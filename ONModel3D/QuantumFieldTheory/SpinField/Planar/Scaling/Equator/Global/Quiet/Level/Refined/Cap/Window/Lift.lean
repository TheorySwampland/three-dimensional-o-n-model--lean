module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Cross

/-! Passing to a common refinement preserves a belt edge.
Empty cells in the finer chart may have coarse labels in the belt.
They can be discarded before testing the cut. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Restricted

open Finset
open Refined.Valuation (Cut Grid edge)
open Refined.Refinement (Ignores Agrees pull mem_pull lift pull_union gap_x gap_y gap_z)

variable {ι κ : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    {S U : Finset ι} {T X : Finset κ} {π : κ → ι}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Finset ι → VonNeumannAlgebra H} {N : Finset κ → VonNeumannAlgebra H}
    {x Ω : H} {wide : ι → ι → Prop} {far : κ → κ → Prop}
    {p : Grid ι} {f : Finset ι → ℝ} {g : Finset κ → ℝ}

omit [Fintype κ] in
theorem ignores_mono (h : Ignores T g) (hT : T ⊆ X) : Ignores X g := by
  intro A
  exact h.eq (by rw [inter_assoc,inter_eq_right.mpr hT])

theorem lifted (h : Agrees M N π) (t : Restricted M x Ω wide S f)
    (u : Restricted N x Ω far T g) (hm : Ignores X N)
    (he : pull π S ∩ X = T) (hf : Ignores S f) (hg : Ignores T g)
    (hp : ∀ i j, p.separated i j → wide i j)
    (hd : ∀ i j, wide (π i) (π j) → far i j) :
    p.energy f = (Refinement.lift p π).energy g ∘ pull π := by
  have hk : T ⊆ X := by rw [← he]; exact inter_subset_right
  have hi : Ignores S (g ∘ pull π) := by
    intro A
    apply hg.eq
    rw [← he]
    ext i
    simp only [mem_inter,mem_pull,and_assoc,and_self_left]
  rw [← Refinement.pull_energy]
  funext A
  rw [← hf.energy p A,← hi.energy p A]
  refine p.intrinsic (gap_x p hp) (gap_y p hp) (gap_z p hp)
    (ok := (· ⊆ S)) (fun h₁ h₂ => h₂.trans h₁) ?_ inter_subset_right
  intro U B C c
  refine h.four (t.reads c).1 (u.restored hm (ignores_mono hg hk) ?_)
  refine ⟨?_,Refinement.pull_disjoint π c.left,Refinement.pull_disjoint π c.right,fun i hi j hj =>
    hd i j (c.apart _ (mem_pull.mp hi) _ (mem_pull.mp hj))⟩
  rw [← pull_union,← pull_union,← he]
  exact inter_subset_inter (fun _ h => mem_pull.mpr (c.valid (mem_pull.mp h))) Subset.rfl

open Refined.Cell (tile algebra index Resolves)
open Refined.Refinement (Extends forget live)
variable {D : ι → Set ℂ} {L : κ → Set ℂ} {j : ι → κ}
    {A E B : Set ℂ} {W : Set ℂ → VonNeumannAlgebra H}
    {p : Grid (Finset ι)} {wide : Finset ι → Finset ι → Prop} {far : Finset κ → Finset κ → Prop}
    {f : Finset (Finset ι) → ℝ} {g : Finset (Finset κ) → ℝ}

theorem transfer (e : Extends W A D L j) (d : Resolves A D B) (a : Resolves A D E)
    (t : Restricted (algebra W A D) x Ω wide (index A D B) f)
    (u : Restricted (algebra W A L) x Ω far (index A L B) g)
    (hf : Ignores (index A D B) f) (hg : Ignores (index A L B) g)
    (hp : ∀ i k, p.separated i k → wide i k)
    (hd : ∀ i k, wide (forget j i) (forget j k) → far i k) :
    edge (p.energy f) (index A D E) = edge ((Refinement.lift p (forget j)).energy g) (index A L E) := by
  have he := e.index_eq d
  rw [inter_eq_left.mpr alive] at he
  rw [lifted e.agrees t u (Refinement.live_algebra W A L) he hf hg hp hd,Refinement.pull_edge]
  exact ((ignores_mono hg alive).energy _).edge.eq (e.index_eq a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Restricted
