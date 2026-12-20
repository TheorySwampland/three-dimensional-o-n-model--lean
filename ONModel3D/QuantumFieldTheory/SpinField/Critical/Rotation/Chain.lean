module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Step
public import NonzeroQFT.InsertionPointOrbitGeometry

/-! Labelled one-component insertion orbits, with an arbitrary mixed
initial word. Positions use the existing midpoint-row coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open scoped InnerProductSpace

variable {N : ℕ+} {M : MomentFamily N} {K : Kernel N} {i : Fin 3}
  {h : Reflected M (coordinateFieldMirror i)} {k l : ℕ}
  {x : Config 2 k} {y : Config 2 l} {t : ℝ}

open ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
  (insertionPointCenters insertionPointCenters_castAdd insertionPointCenters_natAdd
    insertionPointCenters_pos)

theorem Spaced.head (hx : Spaced i t x) (ht : 0 < t) : Spaced i t (prepend i t x) := by
  constructor
  · intro j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp [axis]
    · simp only [prepend_succ,Pi.add_apply,Pi.smul_apply,axis,Pi.single_eq_same,
        smul_eq_mul,mul_one]
      linarith [hx.1 a]
  · intro a b
    refine Fin.cases ?_ (fun u => ?_) a
    · refine Fin.cases ?_ (fun v => ?_) b
      · simp
      · intro _
        simp only [prepend_zero,prepend_succ,Pi.add_apply,Pi.smul_apply,axis,Pi.single_eq_same,
          smul_eq_mul,mul_one]
        rw [abs_sub_comm]
        exact le_trans (by linarith [hx.1 v]) (le_abs_self _)
    · refine Fin.cases ?_ (fun v => ?_) b
      · intro _
        simp only [prepend_zero,prepend_succ,Pi.add_apply,Pi.smul_apply,axis,Pi.single_eq_same,
          smul_eq_mul,mul_one]
        exact le_trans (by linarith [hx.1 u]) (le_abs_self _)
      · intro huv
        simp only [prepend_succ,Pi.add_apply,add_sub_add_right_eq_sub]
        exact hx.2 _ _ (fun he => huv (congrArg Fin.succ he))

def chainLabels (j : Fin N) (n : ℕ) (a : Fin k → Fin N) : Fin (n+k) → Fin N :=
  Fin.append (fun _ : Fin n => j) a

theorem chainLabels_zero (j : Fin N) (a : Fin k → Fin N) (p : Fin (0+k)) :
    chainLabels j 0 a p = a (p.cast (Nat.zero_add k)) := by
  refine Fin.addCases (fun u => u.elim0) (fun u => ?_) p
  have he : (Fin.natAdd 0 u).cast (Nat.zero_add k) = u := Fin.ext (by simp)
  rw [chainLabels,Fin.append_right,he]

theorem centers_zero (i : Fin 3) (t : ℝ) (x : Config 2 k) (p : Fin (0+k)) :
    insertionPointCenters i t 0 x p = x (p.cast (Nat.zero_add k)) := by
  refine Fin.addCases (fun u => u.elim0) (fun u => ?_) p
  have he : (Fin.natAdd 0 u).cast (Nat.zero_add k) = u := Fin.ext (by simp)
  rw [insertionPointCenters_natAdd,he]
  simp

theorem chainLabels_succ (j : Fin N) (n : ℕ) (a : Fin k → Fin N) (p : Fin (n+1+k)) :
    chainLabels j (n+1) a p =
      (Fin.cons j (chainLabels j n a) : Fin (n+k+1) → Fin N) (p.cast (Nat.succ_add n k)) := by
  refine Fin.addCases (fun u => ?_) (fun u => ?_) p
  · refine Fin.cases ?_ (fun r => ?_) u
    · have he : (Fin.castAdd k (0 : Fin (n+1))).cast (Nat.succ_add n k) = 0 :=
        Fin.ext (by simp)
      rw [he,Fin.cons_zero,chainLabels,Fin.append_left]
    · have he : (Fin.castAdd k r.succ).cast (Nat.succ_add n k) = (Fin.castAdd k r).succ :=
        Fin.ext (by simp)
      rw [he,Fin.cons_succ,chainLabels,chainLabels,Fin.append_left,Fin.append_left]
  · have he : (Fin.natAdd (n+1) u).cast (Nat.succ_add n k) = (Fin.natAdd n u).succ :=
      Fin.ext (by simp; omega)
    rw [he,Fin.cons_succ,chainLabels,chainLabels,Fin.append_right,Fin.append_right]

theorem centers_succ (i : Fin 3) (t : ℝ) (n : ℕ) (x : Config 2 k) (p : Fin (n+1+k)) :
    insertionPointCenters i t (n+1) x p =
      prepend i t (insertionPointCenters i t n x) (p.cast (Nat.succ_add n k)) := by
  refine Fin.addCases (fun u => ?_) (fun u => ?_) p
  · refine Fin.cases ?_ (fun r => ?_) u
    · have he : (Fin.castAdd k (0 : Fin (n+1))).cast (Nat.succ_add n k) = 0 :=
        Fin.ext (by simp)
      rw [he,prepend_zero,insertionPointCenters_castAdd]
      simp [axis]
    · have he : (Fin.castAdd k r.succ).cast (Nat.succ_add n k) = (Fin.castAdd k r).succ :=
        Fin.ext (by simp)
      rw [he,prepend_succ,insertionPointCenters_castAdd,insertionPointCenters_castAdd]
      simp only [axis,Fin.val_succ,Nat.cast_add,Nat.cast_one]
      module
  · have he : (Fin.natAdd (n+1) u).cast (Nat.succ_add n k) = (Fin.natAdd n u).succ :=
      Fin.ext (by simp; omega)
    rw [he,prepend_succ,insertionPointCenters_natAdd,insertionPointCenters_natAdd]
    simp only [axis,Nat.cast_add,Nat.cast_one]
    module

theorem Positive.of_cast (hy : Positive i y) (e : k = l)
    (he : ∀ p, x p = y (p.cast e)) : Positive i x := by
  subst l
  have : x = y := funext fun p => he p
  exact this.symm ▸ hy

theorem Spaced.of_cast (hy : Spaced i t y) (e : k = l)
    (he : ∀ p, x p = y (p.cast e)) : Spaced i t x := by
  subst l
  have : x = y := funext fun p => he p
  exact this.symm ▸ hy

theorem Positive.chain (hx : Positive i x) (ht : 0 < t) (n : ℕ) :
    Positive i (insertionPointCenters i t n x) := by
  induction n with
  | zero => exact hx.of_cast (Nat.zero_add k) (centers_zero _ _ _)
  | succ n ih => exact (ih.head ht).of_cast (Nat.succ_add n k) (centers_succ _ _ _ _)

theorem Spaced.chain (hx : Spaced i t x) (ht : 0 < t) (n : ℕ) :
    Spaced i t (insertionPointCenters i t n x) := by
  induction n with
  | zero => exact hx.of_cast (Nat.zero_add k) (centers_zero _ _ _)
  | succ n ih => exact (ih.head ht).of_cast (Nat.succ_add n k) (centers_succ _ _ _ _)

structure Start (N : ℕ+) (i : Fin 3) where
  length : ℕ
  labels : Fin length → Fin N
  positions : Config 2 length
  positive : Positive i positions

namespace PointFamily

variable (V : PointFamily h K)

theorem cast_vector {a : Fin k → Fin N} {b : Fin l → Fin N}
    (e : k = l) (ha : ∀ p, a p = b (p.cast e)) (hx : ∀ p, x p = y (p.cast e)) :
    V.vector k a x = V.vector l b y := by
  subst l
  have he : a = b := funext fun p => ha p
  have hf : x = y := funext fun p => hx p
  rw [he,hf]

def chain (j : Fin N) (t : ℝ) (u : Start N i) (n : ℕ) : h.gram.Space :=
  V.vector (n+u.length) (chainLabels j n u.labels)
    (insertionPointCenters i t n u.positions)

theorem chain_zero (j : Fin N) (t : ℝ) (u : Start N i) :
    V.chain j t u 0 = V.vector u.length u.labels u.positions :=
  V.cast_vector (Nat.zero_add _) (chainLabels_zero j u.labels) (centers_zero i t u.positions)

theorem chain_succ (j : Fin N) (t : ℝ) (u : Start N i) (n : ℕ) :
    V.chain j t u (n+1) =
      V.vector (n+u.length+1) (Fin.cons j (chainLabels j n u.labels))
        (prepend i t (insertionPointCenters i t n u.positions)) :=
  V.cast_vector (Nat.succ_add n _) (chainLabels_succ j n u.labels) (centers_succ i t n u.positions)

theorem chain_one (j : Fin N) (t : ℝ) (u : Start N i) :
    V.chain j t u 1 = V.vector (u.length+1) (Fin.cons j u.labels) (prepend i t u.positions) := by
  rw [V.chain_succ j t u 0]
  let e := congrArg Nat.succ (Nat.zero_add u.length)
  have hs (a : Fin (0+u.length)) : a.succ.cast e = (a.cast (Nat.zero_add u.length)).succ :=
    Fin.ext rfl
  have hz : (0 : Fin (0+u.length+1)).cast e = 0 := Fin.ext rfl
  apply V.cast_vector e
  · intro p
    refine Fin.cases ?_ (fun a => ?_) p
    · rw [hz,Fin.cons_zero,Fin.cons_zero]
    · rw [hs,Fin.cons_succ,Fin.cons_succ,chainLabels_zero]
  · intro p
    refine Fin.cases ?_ (fun a => ?_) p
    · rw [hz,prepend_zero,prepend_zero]
    · rw [hs,prepend_succ,prepend_succ,centers_zero]

theorem chain_symmetric (hd : ChartDensity M K) (j : Fin N) (ht : 0 < t)
    (u v : Start N i) (n m : ℕ) :
    ⟪V.chain j t u (n+1),V.chain j t v m⟫_ℂ =
      ⟪V.chain j t u n,V.chain j t v (m+1)⟫_ℂ := by
  rw [V.chain_succ,V.chain_succ]
  exact V.symmetric hd _ _ j ht (u.positive.chain ht n) (v.positive.chain ht m)

end PointFamily

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
