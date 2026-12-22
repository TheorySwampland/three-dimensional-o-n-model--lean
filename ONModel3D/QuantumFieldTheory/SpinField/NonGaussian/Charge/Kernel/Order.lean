module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Mirror

/-! Geometry shared by the two harmonic kernels and the one-visit
coefficient. A comparison at zero against each reflected site suffices
for both extremal axes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection diagonalReflection
  exists_dist_eq_coord)

@[expose] def HasMirrorOrder (F : Site → ℝ) : Prop :=
  ∀ (n : Normal) (k : ℤ), (latticeFold n k).Lattice → ∀ x : Site,
    (latticeFold n k).commonSide 0 x → F (n.mirror k x) ≤ F x

namespace HasMirrorOrder

variable {F : Site → ℝ} (hF : HasMirrorOrder F)
include hF

theorem axis (x : Site) (i : Fin 3) (k : ℤ)
    (hs : (0 ≤ k ∧ 2*x i ≤ k) ∨ (k ≤ 0 ∧ k ≤ 2*x i)) :
    F (axisReflection i k x) ≤ F x := by
  rw [← Normal.axis_mirror]
  apply hF _ _ (lattice_axis i k)
  simp only [Bridge.Position.Fold.commonSide,latticeFold,Pi.zero_apply,Normal.axis_ht]
  omega

theorem zero_mirror (n : Normal) (hL : (latticeFold n 0).Lattice) (x : Site) :
    F (n.mirror 0 x) = F x := by
  have h (y : Site) : F (n.mirror 0 y) ≤ F y := by
    apply hF _ _ hL
    simp only [Bridge.Position.Fold.commonSide,latticeFold,map_zero]
    omega
  have hrev := h (n.mirror 0 x)
  rw [n.mirror_mirror] at hrev
  exact le_antisymm (h x) hrev

theorem reflect_zero (x : Site) (i : Fin 3) : F (axisReflection i 0 x) = F x := by
  rw [← Normal.axis_mirror]
  exact hF.zero_mirror _ (lattice_axis i 0) x

theorem abs_coord (x : Site) : F (fun i => |x i|) = F x := by
  let fixSign (i : Fin 3) (v : Site) := Function.update v i |v i|
  have h (i : Fin 3) (v : Site) : F (fixSign i v) = F v := by
    rcases le_total 0 (v i) with hi | hi
    · simp [fixSign,abs_of_nonneg hi]
    · simpa only [fixSign,abs_of_nonpos hi,axisReflection,zero_sub] using hF.reflect_zero v i
  have he : (fun i => |x i|) = fixSign 2 (fixSign 1 (fixSign 0 x)) := by
    funext i
    fin_cases i <;> simp [fixSign]
  rw [he,h,h,h]

theorem transfer (i j : Fin 3) (hij : i ≠ j) (x : Site)
    (hi : 0 ≤ x i) (hj : 0 ≤ x j) :
    F (diagonalReflection i j (-1) (x i) x) ≤ F x := by
  rw [← Normal.diag_mirror i j hij (-1) (.inr rfl)]
  apply hF _ _ (lattice_diagonal i j hij (-1) (.inr rfl) _)
  simp only [Bridge.Position.Fold.commonSide,latticeFold,Pi.zero_apply,Normal.diag_ht]
  omega

theorem one_norm (x : Site) :
    F (Pi.single 0 ((∑ i, (x i).natAbs : ℕ) : ℤ)) ≤ F x := by
  let y : Site := fun i => |x i|
  let z := diagonalReflection 0 1 (-1) (y 0) y
  have h₁ : F z ≤ F y := hF.transfer 0 1 (by decide) y (abs_nonneg _) (abs_nonneg _)
  have hz : z 0 = |x 0| + |x 1| := by simp [z,y,diagonalReflection]
  have h₂ := hF.transfer 0 2 (by decide) z
    (by rw [hz]; positivity) (by simp [z,y,diagonalReflection])
  have he : diagonalReflection 0 2 (-1) (z 0) z =
      Pi.single 0 ((∑ i, (x i).natAbs : ℕ) : ℤ) := by
    funext i
    fin_cases i <;> simp [z,y,diagonalReflection,Fin.sum_univ_three]
  rw [he] at h₂
  exact (h₂.trans h₁).trans_eq (hF.abs_coord x)

theorem antitone : Antitone (fun r : ℕ => F (Pi.single 0 (r : ℤ))) := by
  intro r s hrs
  let y : Site := Pi.single 0 (r : ℤ)
  have h := hF.axis y 0 ((s : ℤ)+r) (.inl (by simp only [y,Pi.single_eq_same]; omega))
  have he : axisReflection 0 ((s : ℤ)+r) y = Pi.single 0 (s : ℤ) := by
    funext i
    by_cases hi : i = 0 <;> simp [axisReflection,y,hi]
  rw [he] at h
  exact h

theorem axis_le {u : ℕ} {z : Site} (h : (∑ i, (z i).natAbs) ≤ u) :
    F (Pi.single 0 (u : ℤ)) ≤ F z :=
  (hF.antitone h).trans (hF.one_norm z)

theorem erase (x : Site) (i : Fin 3) : F x ≤ F (Function.update x i 0) := by
  have h := hF.axis (Function.update x i 0) i (x i)
    (by rw [Function.update_self]; omega)
  simpa only [axisReflection,Function.update_self,sub_zero,Function.update_idem,
    Function.update_eq_self] using h

theorem swap (x : Site) (i : Fin 3) :
    F (fun j => x (Equiv.swap 0 i j)) = F x := by
  by_cases hi : 0 = i
  · subst i; simp
  have h := hF.zero_mirror _ (lattice_diagonal 0 i hi (-1) (.inr rfl) 0) x
  rw [Normal.diag_mirror] at h
  have he : diagonalReflection 0 i (-1) 0 x = fun j => x (Equiv.swap 0 i j) := by
    funext j
    by_cases hj : j = 0
    · subst j; simp [diagonalReflection]
    by_cases hk : j = i
    · subst j; simp [diagonalReflection,hj]
    · simp [diagonalReflection,hj,hk,Equiv.swap_apply_of_ne_of_ne hj hk]
  rwa [he] at h

theorem le_axis_coord (x : Site) (i : Fin 3) :
    F x ≤ F (Pi.single 0 ((x i).natAbs : ℤ)) := by
  let y : Site := fun j => x (Equiv.swap 0 i j)
  let z : Site := fun j => |y j|
  have he : F z = F x := (hF.abs_coord y).trans (hF.swap x i)
  have hx : Function.update (Function.update z 1 0) 2 0 =
      Pi.single 0 ((x i).natAbs : ℤ) := by
    funext j
    fin_cases j <;> simp [z,y]
  exact he.symm.le.trans (((hF.erase z 1).trans (hF.erase _ 2)).trans_eq (congrArg F hx))

theorem le_axis {v : ℕ} {x : Site} (h : (v : ℝ) ≤ ‖x‖) :
    F x ≤ F (Pi.single 0 (v : ℤ)) := by
  obtain ⟨i,hi⟩ := exists_dist_eq_coord x 0
  simp only [dist_zero_right,Pi.zero_apply,Int.cast_zero,sub_zero] at hi
  rw [hi] at h
  have ht : (v : ℤ) ≤ |x i| := by exact_mod_cast h
  rw [← Int.natCast_natAbs] at ht
  exact (hF.le_axis_coord x i).trans (hF.antitone (Int.ofNat_le.mp ht))

end HasMirrorOrder
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge
