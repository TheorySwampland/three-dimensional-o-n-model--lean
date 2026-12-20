module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.WholePlane

/-! Coordinates on the two-sheeted diagonal periodic quotient of
continuity/periodic.md. In the i,j plane, the height xᵢ + ε xⱼ is taken
modulo 2L and xᵢ modulo L. The other coordinate also has period L. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open Filter StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (diagonalReflection)
open scoped Classical

/-- The height coordinate replaces the jth coordinate. -/
abbrev SkewTorus (k : ℕ) (j : Fin 3) :=
  ZMod (2^(k+3)) × ({l : Fin 3 // l ≠ j} → ZMod (2^(k+2)))

variable (k : ℕ) (i j : Fin 3) (ε : ℤ)

def skewProjection : Site →+ SkewTorus k j where
  toFun x := (↑(x i + ε * x j), fun l => ↑(x l.val))
  map_zero' := by ext <;> simp
  map_add' x y := by
    ext <;> simp [mul_add]
    ring

/-- Forget which sheet contains the point. -/
def reduceHeight : ZMod (2^(k+3)) →+* ZMod (2^(k+2)) :=
  ZMod.castHom (pow_dvd_pow 2 (show k+2 ≤ k+3 by omega)) _

theorem reduceHeight_int (a : ℤ) :
    reduceHeight k (↑a) = (↑a : ZMod (2^(k+2))) := map_intCast _ _

theorem reduceHeight_half (x : ZMod (2^(k+3))) (hx : x.val = 2^(k+2)) :
    reduceHeight k x = 0 := by
  rw [reduceHeight, ZMod.castHom_apply, ZMod.cast_eq_val, hx, ZMod.natCast_self]

theorem eventually_injOn_skew (hij : i ≠ j) (hε : ε = 1 ∨ ε = -1) (S : Finset Site) :
    ∀ᶠ k in atTop, Set.InjOn (skewProjection k i j ε) (S : Set Site) := by
  filter_upwards [eventually_injOn_dyadic S] with k hk x hx y hy he
  apply hk hx hy
  have hrest (l : Fin 3) (hl : l ≠ j) :
      (↑(x l) : ZMod (2^(k+2))) = ↑(y l) :=
    congrFun (congrArg Prod.snd he) ⟨l,hl⟩
  funext l
  by_cases hl : l = j
  · subst l
    have ht := congrArg (reduceHeight k) (congrArg Prod.fst he)
    change reduceHeight k (↑(x i + ε * x j)) = reduceHeight k (↑(y i + ε * y j)) at ht
    rw [reduceHeight_int,reduceHeight_int,Int.cast_add,Int.cast_add,hrest i hij,
      add_right_inj] at ht
    rcases hε with rfl | rfl <;> simpa [dyadicProjection] using ht
  · exact hrest l hl

def skewFlipFun (x : SkewTorus k j) : SkewTorus k j :=
  (-x.1, fun l => if l.val = i then x.2 l - reduceHeight k x.1 else x.2 l)

theorem skewFlip_twice : Function.Involutive (skewFlipFun k i j) := by
  intro x
  ext l
  · simp [skewFlipFun]
  · by_cases h : l.val = i <;> simp [skewFlipFun,h]

def skewFlip : SkewTorus k j ≃+ SkewTorus k j where
  toFun := skewFlipFun k i j
  invFun := skewFlipFun k i j
  left_inv := skewFlip_twice k i j
  right_inv := skewFlip_twice k i j
  map_add' x y := by
    ext l
    · simp [skewFlipFun,add_comm]
    · by_cases h : l.val = i <;> simp [skewFlipFun,h]
      ring

theorem project_diagonal (hij : i ≠ j) (hε : ε = 1 ∨ ε = -1) (x : Site) :
    skewProjection k i j ε (diagonalReflection i j ε 0 x) =
      skewFlip k i j (skewProjection k i j ε x) := by
  change _ = skewFlipFun k i j _
  ext l
  · rcases hε with rfl | rfl <;>
      simp [skewProjection,skewFlipFun,diagonalReflection,hij.symm]
  · have hl := l.property
    by_cases h : l.val = i
    · simp only [skewProjection,AddMonoidHom.coe_mk,ZeroHom.coe_mk,skewFlipFun,h,
        ite_eq_left,diagonalReflection]
      rw [reduceHeight_int,Int.cast_add,Int.cast_sub,Int.cast_zero]
      ring
    · simp [skewProjection,skewFlipFun,h,hl,diagonalReflection]

theorem preservesBonds_skew (hij : i ≠ j) (hε : ε = 1 ∨ ε = -1) :
    PreservesBonds (skewProjection k i j ε) (skewFlip k i j) (Equiv.swap i j) := by
  intro l
  rw [← project_diagonal k i j ε hij hε]
  by_cases hi : l = i
  · subst l
    have h : diagonalReflection i j ε 0 (Pi.single i 1) = Pi.single j (-ε) := by
      funext s
      by_cases h : s = i
      · simp [h,diagonalReflection,hij,hij.symm]
      by_cases h' : s = j <;> simp [diagonalReflection,h,h',hij.symm]
    rw [h,Equiv.swap_apply_left]
    rcases hε with rfl | rfl <;> simp [Pi.single_neg]
  by_cases hj : l = j
  · subst l
    have h : diagonalReflection i j ε 0 (Pi.single j 1) = Pi.single i (-ε) := by
      funext s
      by_cases h : s = i
      · simp [h,diagonalReflection]
      by_cases h' : s = j <;> simp [diagonalReflection,h,h',hij,hij.symm]
    rw [h,Equiv.swap_apply_right]
    rcases hε with rfl | rfl <;> simp [Pi.single_neg]
  left
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  apply congrArg
  funext s
  by_cases h : s = i
  · simp [h,diagonalReflection,Ne.symm hi,Ne.symm hj]
  by_cases h' : s = j <;> simp [diagonalReflection,h,h',Ne.symm hi,Ne.symm hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
