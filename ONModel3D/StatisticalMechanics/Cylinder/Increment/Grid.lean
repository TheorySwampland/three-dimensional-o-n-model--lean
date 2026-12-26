module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Radius

/-! The overlap of a square and its translate on the horizontal torus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

open Stiffness.Spectrum

variable {m n : ℕ} {a b : ℕ →₀ ℝ}

variable {M : ℕ} {c : ℝ}

abbrev Grid (M : ℕ) := Fin M × Fin M

def place (L : ℕ+) (i : Grid M) : Square L := ![i.1.val,i.2.val]

theorem card_grid (M : ℕ) : Fintype.card (Grid M) = M^2 := by
  simp [Grid,pow_two]

theorem place_injective (hM : M ≤ L.val) :
    Function.Injective (place (M := M) L) := by
  intro i j he
  have h (x : Fin M) : (x.val : ZMod L.val).val = x.val :=
    ZMod.val_natCast_of_lt (x.isLt.trans_le hM)
  apply Prod.ext
  · apply Fin.ext
    rw [← h i.1, ← h j.1]
    exact congrArg ZMod.val (congrFun he 0)
  · apply Fin.ext
    rw [← h i.2, ← h j.2]
    exact congrArg ZMod.val (congrFun he 1)

def shifted (M r : ℕ) (i : Fin (M-2*r)) : Fin M := ⟨i.val + r, by omega⟩

theorem exists_shifted {r : ℕ} (x : ZMod L.val) (h : x.valMinAbs.natAbs ≤ r)
    (i : Fin (M-2*r)) :
    ∃ j : Fin M, (j.val : ZMod L.val) - (shifted M r i).val = x := by
  let q : ℤ := (i.val : ℤ) + r + x.valMinAbs
  have hq : 0 ≤ q := by unfold q; omega
  refine ⟨⟨q.toNat,by unfold q; omega⟩, ?_⟩
  dsimp only [shifted]
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hq]
  simp [q, ZMod.coe_valMinAbs]

def copies (M : ℕ) (x : Square L) :=
  (Finset.univ : Finset (Grid M × Grid M)).filter
    fun q => place L q.2 - place L q.1 = x

theorem copies_le (hM : M ≤ L.val) (x : Square L) :
    (copies M x).card ≤ M^2 := by
  rw [← card_grid, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) ?_
  intro i hi j hj he
  have h₁ := (Finset.mem_filter.mp hi).2
  have h₂ := (Finset.mem_filter.mp hj).2
  apply Prod.ext he
  apply place_injective hM
  rw [he] at h₁
  exact sub_left_inj.mp (h₁.trans h₂.symm)

theorem le_copies (M : ℕ) (x : Square L) :
    (M-2*radius x)^2 ≤ (copies M x).card := by
  have hs (i : Grid (M-2*radius x)) :
      ∃ j : Grid M, place L j - place L (shifted M (radius x) i.1,shifted M (radius x) i.2) = x := by
    obtain ⟨a,ha⟩ := exists_shifted (x 0) (radius_le x 0) i.1
    obtain ⟨b,hb⟩ := exists_shifted (x 1) (radius_le x 1) i.2
    refine ⟨(a,b),?_⟩
    funext k
    fin_cases k
    · exact ha
    · exact hb
  choose j hj using hs
  rw [← card_grid,← Finset.card_univ]
  refine Finset.card_le_card_of_injOn
    (fun i => ((shifted M (radius x) i.1, shifted M (radius x) i.2), j i))
    (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj i⟩) ?_
  intro i _ l _ he
  have hq := congrArg Prod.fst he
  simp only [Prod.mk.injEq,shifted,Fin.mk.injEq,add_left_inj] at hq
  exact Prod.ext (Fin.ext hq.1) (Fin.ext hq.2)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
