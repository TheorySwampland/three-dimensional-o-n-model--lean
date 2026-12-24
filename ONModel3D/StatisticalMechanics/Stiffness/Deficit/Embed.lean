module

public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Outer
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Column
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Face

/-! A column over a free square section inside a finite quotient of the lattice.
The sites and bonds of the column are embedded in the quotient, and all bonds
of the quotient between its sites belong to the column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit

open MeasureTheory PhaseDiagram LeeYang
open FixedCenter.Large.Cylinder (Plate Bond left right source sink mem_face)
open PhaseDiagram.XY.Current (internalBonds mem_internal)
open LayerChain (face)

variable {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T} {L n : ℕ}


/-- The sites of a column with `n` steps. -/
abbrev Cell (L n : ℕ) : Type := Fin (n + 1) × Plate 0 L

/-- The lateral bonds of the layers and the bonds between the layers. -/
abbrev Rung (L n : ℕ) : Type := (Fin (n + 1) × Bond 0 L) ⊕ (Fin n × Plate 0 L)

/-- The place of a site of the column in the lattice. -/
def spot (x : Cell L n) : Site := Pi.single 0 (x.1.val : ℤ) + x.2.val

/-- The place of a bond of the column. -/
def rung (b : Rung L n) : Site × Fin 3 :=
  Sum.elim (fun b => (spot (b.1, left b.2), b.2.val.2)) (fun b => (spot (b.1.castSucc, b.2), 0)) b

theorem spot_zero (x : Cell L n) : spot x 0 = x.1.val := by
  have h := (mem_face.mp x.2.property).2
  simp [spot, h]

theorem spot_other (x : Cell L n) {d : Fin 3} (hd : d ≠ 0) : spot x d = x.2.val d := by
  simp [spot, Pi.single_eq_of_ne hd]

theorem spot_injective : Function.Injective (spot (L := L) (n := n)) := by
  intro x y h
  have h0 := congrFun h 0
  rw [spot_zero, spot_zero, Nat.cast_inj] at h0
  refine Prod.ext (Fin.ext h0) (Subtype.ext (funext fun d => ?_))
  by_cases hd : d = 0
  · rw [hd, (mem_face.mp x.2.property).2, (mem_face.mp y.2.property).2]
  · rw [← spot_other x hd, ← spot_other y hd, h]

theorem abs_spot_le (x : Cell L n) (d : Fin 3) : -((n + L : ℕ) : ℤ) ≤ spot x d ∧ spot x d ≤ (n + L : ℕ) := by
  by_cases hd : d = 0
  · have := x.1.isLt
    rw [hd, spot_zero]
    omega
  · have h := (mem_face.mp x.2.property).1 d
    rw [spot_other x hd]
    omega

theorem spot_mem (x : Cell L n) : spot x ∈ box (n + L + 1) := by
  refine (Pressure.box_mem_iff _ _).mpr fun d => ?_
  have := abs_spot_le x d
  omega

theorem spot_step_mem (x : Cell L n) (d : Fin 3) : spot x + Pi.single d 1 ∈ box (n + L + 1) := by
  refine (Pressure.box_mem_iff _ _).mpr fun k => ?_
  have h := abs_spot_le x k
  have h1 : (Pi.single d 1 : Site) k = 0 ∨ (Pi.single d 1 : Site) k = 1 := by
    by_cases hk : k = d
    · subst hk
      exact .inr (Pi.single_eq_same _ _)
    · exact .inl (Pi.single_eq_of_ne hk _)
  rw [Pi.add_apply]
  omega

/-- The two endpoints of the bonds of the column. -/
theorem rung_ends (b : Rung L n) : (rung b).1 = spot (source left n b) ∧
    (rung b).1 + Pi.single (rung b).2 1 = spot (sink right n b) := by
  cases b with
  | inl b =>
    refine ⟨rfl, ?_⟩
    change Pi.single 0 (b.1.val : ℤ) + b.2.val.1 + Pi.single b.2.val.2 1 = Pi.single 0 (b.1.val : ℤ) +
      StatisticalMechanics.target b.2.val
    rw [add_assoc]
    rfl
  | inr b =>
    refine ⟨rfl, ?_⟩
    change Pi.single 0 (b.1.val : ℤ) + b.2.val + Pi.single 0 1 = Pi.single 0 ((b.1.val + 1 : ℕ) : ℤ) + b.2.val
    rw [add_right_comm, ← Pi.single_add]
    push_cast
    rfl

theorem rung_injective : Function.Injective (rung (L := L) (n := n)) := by
  intro a b h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
  have hs : source left n a = source left n b :=
    spot_injective ((rung_ends a).1.symm.trans (h1.trans (rung_ends b).1))
  have hd (b : Fin (n + 1) × Bond 0 L) : b.2.val.2 ≠ 0 :=
    FixedCenter.Large.Cylinder.bond_dir_ne b.2
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      obtain ⟨h3, h4⟩ := Prod.ext_iff.mp hs
      exact congrArg _ (Prod.ext h3 (Subtype.ext (Prod.ext (congrArg Subtype.val h4) h2)))
    | inr b => exact absurd h2 (hd a)
  | inr a =>
    cases b with
    | inl b => exact absurd h2.symm (hd b)
    | inr b =>
      obtain ⟨h3, h4⟩ := Prod.ext_iff.mp hs
      exact congrArg _ (Prod.ext (Fin.castSucc_injective _ h3) h4)

/-- A bond of the lattice between two sites of the column. -/
theorem exists_rung (x y : Cell L n) (d : Fin 3) (h : spot x + Pi.single d 1 = spot y) :
    ∃ b : Rung L n, rung b = (spot x, d) := by
  by_cases hd : d = 0
  · subst hd
    have h0 := congrFun h 0
    rw [Pi.add_apply, spot_zero, spot_zero, Pi.single_eq_same] at h0
    have hx : x.1.val < n := by
      have := y.1.isLt
      omega
    exact ⟨.inr (⟨x.1.val, hx⟩, x.2), rfl⟩
  · have h0 := congrFun h 0
    rw [Pi.add_apply, spot_zero, spot_zero, Pi.single_eq_of_ne (Ne.symm hd), add_zero, Nat.cast_inj] at h0
    have h1 : x.2.val + (Pi.single d 1 : Site) = y.2.val := by
      have h2 : (Pi.single 0 (x.1.val : ℤ) : Site) + (x.2.val + Pi.single d 1) =
          Pi.single 0 (x.1.val : ℤ) + y.2.val := by
        rw [← add_assoc]
        refine h.trans ?_
        rw [spot, h0]
      exact add_left_cancel h2
    have hm : (x.2.val, d) ∈ internalBonds (face 0 L) :=
      mem_internal.mpr ⟨x.2.property, (congrArg (· ∈ face 0 L) h1).mpr y.2.property⟩
    exact ⟨.inl (x.1, ⟨_, hm⟩), rfl⟩

section Quotient

/-- The sites outside the column. -/
abbrev Rest (p : Site →+ T) (L n : ℕ) : Type := {z : T // z ∉ Set.range fun x : Cell L n => p (spot x)}

open scoped Classical in
instance (p : Site →+ T) (L n : ℕ) : Fintype (Rest p L n) := Subtype.fintype _

/-- The sites of the quotient, split into the column and the rest. -/
def split (hp : Set.InjOn p (box (n + L + 1) : Set Site)) : Cell L n ⊕ Rest p L n ≃ T :=
  Equiv.ofBijective (Sum.elim (fun x => p (spot x)) Subtype.val) (by
    constructor
    · refine Function.Injective.sumElim (fun x y h => spot_injective (hp (spot_mem x) (spot_mem y) h))
        Subtype.val_injective fun x z h => z.property ⟨x, h⟩
    · intro z
      by_cases hz : z ∈ Set.range fun x : Cell L n => p (spot x)
      · obtain ⟨x, hx⟩ := hz
        exact ⟨.inl x, hx⟩
      · exact ⟨.inr ⟨z, hz⟩, rfl⟩)

omit [Fintype T] in
theorem split_inl (hp : Set.InjOn p (box (n + L + 1) : Set Site)) (x : Cell L n) :
    split hp (.inl x) = p (spot x) := rfl

/-- The bonds of the column in the quotient. -/
def bondMap (p : Site →+ T) (b : Rung L n) : T × Fin 3 := (p (rung b).1, (rung b).2)

omit [Fintype T] in
theorem isInside_split (hp : Set.InjOn p (box (n + L + 1) : Set Site)) :
    IsInside (split hp) Prod.fst (FixedCenter.Large.target p) (source left n) (sink right n)
      (bondMap (L := L) p) where
  inj a b h := by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    refine rung_injective (Prod.ext (hp ?_ ?_ h1) h2)
    · rw [(rung_ends a).1]
      exact spot_mem _
    · rw [(rung_ends b).1]
      exact spot_mem _
  source b := congrArg p (rung_ends b).1
  target b := by
    change p (rung b).1 + p (Pi.single (rung b).2 1) = _
    rw [← map_add, (rung_ends b).2]
    rfl
  full f x y hx hy := by
    change f.1 = p (spot x) at hx
    change f.1 + p (Pi.single f.2 1) = p (spot y) at hy
    rw [hx, ← map_add] at hy
    obtain ⟨b, hb⟩ := exists_rung x y f.2 (hp (spot_step_mem x f.2) (spot_mem y) hy)
    refine ⟨b, ?_⟩
    rw [bondMap, hb]
    exact Prod.ext hx.symm rfl

end Quotient

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit
end
