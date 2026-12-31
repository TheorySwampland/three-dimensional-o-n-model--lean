module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry.Adj
public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Cube
import Mathlib.Tactic

/-! A positive coordinate walk is represented by the set of step
origins. Concatenation and projection to the torus may erase loops. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Spread

open Finset Typical Resistance.Geometry

def advance (x : Site) (d : Fin 3) (v : Site) := x + Pi.single d (v d)

def leg (x : Site) (d : Fin 3) (v : Site) : Finset Site :=
  (range (v d).toNat).image fun t : ℕ => x + Pi.single d (t : ℤ)

variable {x y z v : Site} {d e : Fin 3} {s b : ℕ}

theorem coord {x : Site} (hx : x ∈ box b) (j : Fin 3) :
    -(b:ℤ) ≤ x j ∧ x j ≤ b :=
  mem_Icc.mp (Fintype.mem_piFinset.mp hx j)

theorem step_box (hx : x ∈ box b) (d : Fin 3) {a : ℤ} (h : 0 ≤ a) (h' : a ≤ s) :
    x + Pi.single d a ∈ box (b+s) := by
  refine Fintype.mem_piFinset.mpr fun j => mem_Icc.mpr ?_
  have hj := coord hx j
  by_cases he : j = d
  · simp only [he,Pi.add_apply,Pi.single_eq_same,Nat.cast_add]
    subst j
    omega
  simp only [Pi.add_apply,Pi.single_eq_of_ne he,add_zero,Nat.cast_add]
  omega

theorem advance_box (hx : x ∈ box b) (d : Fin 3) (hv : v ∈ cube s) :
    advance x d v ∈ box (b+s) :=
  step_box hx d (mem_cube.mp hv d).1 (mem_cube.mp hv d).2.le

theorem leg_box (hx : x ∈ box b) (d : Fin 3) (hv : v ∈ cube s) :
    leg x d v ⊆ box (b+s) := by
  intro z hz
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
  have := mem_range.mp ht
  have := (mem_cube.mp hv d).2
  exact step_box hx d (by omega) (by omega)

theorem leg_card (x : Site) (d : Fin 3) (hv : v ∈ cube s) :
    (leg x d v).card ≤ s := by
  have := (mem_cube.mp hv d).2
  exact card_image_le.trans ((card_range _).le.trans (by omega))

theorem leg_fixed (h : d ≠ e) (hz : z ∈ leg x d v) : z e = x e := by
  obtain ⟨t,_,rfl⟩ := mem_image.mp hz
  simp only [Pi.add_apply,Pi.single_eq_of_ne h.symm,add_zero]

theorem advance_fixed (h : d ≠ e) (x v : Site) : advance x d v e = x e := by
  simp only [advance,Pi.add_apply,Pi.single_eq_of_ne h.symm,add_zero]

private theorem travel (x : Site) (d : Fin 3) (m : ℕ) :
    ∃ U ⊆ (range m).image (fun t : ℕ => x + Pi.single d (t:ℤ)),
      Sign.Route Adj x (x + Pi.single d (m:ℤ)) U := by
  induction m with
  | zero =>
    have he : x + (Pi.single d (↑(0:ℕ) : ℤ) : Site) = x := by simp
    rw [he]
    exact ⟨∅,empty_subset _,.here x⟩
  | succ m ih =>
    obtain ⟨U,hU,hp⟩ := ih
    have he : Adj (x + Pi.single d (m:ℤ)) (x + Pi.single d ((m+1:ℕ):ℤ)) := by
      refine ⟨d,.inl ?_⟩
      funext j
      by_cases h : j = d <;> simp [h,add_assoc]
    obtain ⟨V,hV,hq⟩ := (Sign.Route.here _).prepend he
    obtain ⟨W,hW,hw⟩ := hp.join hq
    refine ⟨W,hW.trans (union_subset ?_ (hV.trans ?_)),hw⟩
    · exact hU.trans (image_subset_image (range_mono (Nat.le_succ m)))
    rw [insert_empty_eq, singleton_subset_iff]
    exact mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_self _))

theorem walk (x : Site) (d : Fin 3) (hv : v ∈ cube s) :
    ∃ U ⊆ leg x d v, Sign.Route Adj x (advance x d v) U := by
  have h := travel x d (v d).toNat
  rw [Int.toNat_of_nonneg (mem_cube.mp hv d).1] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Spread
