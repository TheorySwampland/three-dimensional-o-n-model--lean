module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Step.Direct

/-! Enumerate all possible children of the private update in one
common order. The Fourier expansion on a smaller support extends by
the constant one in each unused child. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full

open Report Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Packing (Grid)
open scoped Classical

variable {m : ℕ} {r : ℝ} {A : Type}

def row (m : ℕ) (r : ℝ) : Active m r :=
  ⟨zone m r,mem_powerset.mpr (Subset.refl _)⟩

abbrev Child (m : ℕ) (r : ℝ) := Fin (zone m r).card

def position (m : ℕ) (r : ℝ) (i : Child m r) : Site :=
  (site (zone m r) i).val

theorem position_inj (m : ℕ) (r : ℝ) : Function.Injective (position m r) :=
  fun _ _ h => site_inj _ (Subtype.ext h)

variable (s : Active m r)

def index (i : Fin s.val.card) : Child m r :=
  (zone m r).equivFin ⟨site s.val i,mem_powerset.mp s.property (site_mem _ _)⟩

theorem index_site (i : Fin s.val.card) : site (zone m r) (index s i) = site s.val i := by
  simp [site,index]

theorem index_inj : Function.Injective (index s) := by
  intro i j h
  exact site_inj _ (by rw [← index_site s,← index_site s j,h])

def fill (c : A) (a : Child m r → A) : Site → A :=
  Function.extend (position m r) a (fun _ => c)

theorem fill_index (c : A) (a : Child m r → A) (i : Fin s.val.card) :
    fill c a (site s.val i).val = a (index s i) := by
  rw [← index_site s i]
  exact (position_inj m r).extend_apply a _ _

def weight (mark : Fin 2 → A → ℝ) (j : Fin s.val.card → Mode A) : Child m r → A → ℝ :=
  Function.extend (index s) (fun i a => read mark a (j i)) 1

theorem weight_index (mark : Fin 2 → A → ℝ) (j : Fin s.val.card → Mode A)
    (i : Fin s.val.card) (a : A) :
    weight s mark j (index s i) a = read mark a (j i) :=
  congrFun ((index_inj s).extend_apply _ _ _) a

theorem product (mark : Fin 2 → A → ℝ) (j : Fin s.val.card → Mode A)
    (c : A) (a : Child m r → A) :
    (∏ i, weight s mark j i (a i)) = observable mark (fill c a) s.val j := by
  let f (i : Fin s.val.card) := read mark (a (index s i)) (j i)
  have he : observable mark (fill c a) s.val j = ∏ i, f i := by
    simp only [observable,fill_index,f]
  rw [he,← prod_extend_one_of_injective f (index_inj s) (fun _ => mem_univ _)]
  refine prod_congr rfl fun i _ => ?_
  by_cases hh : ∃ u, index s u = i
  · obtain ⟨u,rfl⟩ := hh
    rw [weight_index,(index_inj s).extend_apply]
  simp only [weight,Function.extend_apply' _ _ _ hh,Pi.one_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end
