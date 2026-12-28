module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Axis.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window.Remote

/-! The three offsets may be chosen independently while keeping
the axial price. The transverse moves use diagonal lattice mirrors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Axis

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian NonGaussian.NearLeg Bridge Bridge.Arm
open NonGaussian.Threshold (axial)
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Return (Active)
open Scaling.Thermal.Length.Ratio.Window (width_pos local_estimate)
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection diagonalReflection)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {i D R : ℕ}
    {v y : Site} {d : ℤ}

private theorem plane (hν : Active ν)
    (hi : 5 ≤ i) (hD : 8 * (R:ℝ) ≤ D) (hd : 64*(2:ℝ)^i ≤ D) (ρ : ℝ)
    (n : Normal) (k : ℤ) (hl : (Charge.latticeFold n k).Lattice)
    (hk : 0 ≤ k) (hv : k ≤ n.ht v) (hp : (D:ℤ) ≤ 8*(n.mirror k v) 0)
    (hy : (D:ℤ) ≤ 8*(n.mirror k (-y)) 0) :
    fourPoint ν 0 0 v (-y) ≤ fourPoint ν 0 0 (n.mirror k v) (-y) + debit ν ρ i R := by
  have hs : (Charge.latticeFold n k).commonSide 0 (n.mirror k v) := by
    left
    simp only [Charge.latticeFold,map_zero,n.ht_mirror]
    omega
  have ht := outward hν hi hD hd ρ n k hl hs (norm_lower hp) (norm_lower hy)
  rwa [n.mirror_mirror] at ht

theorem move_axis (hν : Active ν)
    (hi : 5 ≤ i) (hD : 8 * (R:ℝ) ≤ D) (hd : 64*(2:ℝ)^i ≤ D) (ρ : ℝ) (hy : Inner i y)
    (hv : (D:ℤ) ≤ 2*v 0) (hc : 0 ≤ d) (hs : 32*d ≤ D) :
    fourPoint ν 0 0 v (-y) ≤
      fourPoint ν 0 0 (axisReflection 0 (2*v 0-d) v) (-y) + debit ν ρ i R := by
  have ht := hy.coord hd 0
  have hn := neg_le_abs (y 0)
  rw [← Normal.axis_mirror]
  refine plane hν hi hD hd ρ _ _ (Charge.lattice_axis 0 _) (by omega) ?_ ?_ ?_
  · rw [Normal.axis_ht]; omega
  · simp only [Normal.axis_mirror,axisReflection,Function.update_self]
    omega
  · simp only [Normal.axis_mirror,axisReflection,Function.update_self,Pi.neg_apply]
    omega

theorem move_diagonal (hν : Active ν)
    (hi : 5 ≤ i) (hD : 8 * (R:ℝ) ≤ D) (hd : 64*(2:ℝ)^i ≤ D) (ρ : ℝ) (hy : Inner i y)
    {j : Fin 3} (hj : 0 ≠ j) (hv : (D:ℤ) ≤ 2*v 0) (hv' : 0 ≤ v j)
    (hc : 0 ≤ d) (hs : 32*d ≤ D) :
    fourPoint ν 0 0 v (-y) ≤
      fourPoint ν 0 0 (diagonalReflection 0 j 1 (v 0+v j-d) v) (-y) + debit ν ρ i R := by
  have ht := hy.coord hd j
  have hn := neg_le_abs (y j)
  rw [← Normal.diag_mirror _ _ hj _ (.inl rfl)]
  refine plane hν hi hD hd ρ _ _ (Charge.lattice_diagonal 0 j hj 1 (.inl rfl) _)
    (by omega) ?_ ?_ ?_
  · rw [Normal.diag_ht,one_mul]; omega
  · simp only [Normal.diag_mirror,diagonalReflection,ite_true,one_mul]
    omega
  · simp only [Normal.diag_mirror,diagonalReflection,ite_true,one_mul,Pi.neg_apply]
    omega

theorem move (hν : Active ν) (hi : 5 ≤ i)
    (hD : 8 * (R:ℝ) ≤ D) (hd : 64*(2:ℝ)^i ≤ D) (ρ : ℝ) (hy : Inner i y)
    (hv : Directed D v) (z : Offset D) :
    fourPoint ν 0 0 v (-y) ≤ fourPoint ν 0 0 (landing v z) (-y) + 3 * debit ν ρ i R := by
  let a : Site := axisReflection 0 (2*v 0 - (z 0).val) v
  let b : Site := diagonalReflection 0 1 1 (a 0+a 1-(z 1).val) a
  have ha : a 0 = v 0 - (z 0).val := by simp [a,axisReflection]; ring
  have hb : b 0 = a 0 - (z 1).val := by simp [b,diagonalReflection]; ring
  have he : diagonalReflection 0 2 1 (b 0+b 2-(z 2).val) b = landing v z := by
    funext j
    fin_cases j <;> simp [landing,b,a,diagonalReflection,axisReflection] <;> ring
  have h₀ := offset_bound z 0
  have h₁ := offset_bound z 1
  have h₂ := offset_bound z 2
  have hx := hv.1
  have hx₀ := move_axis hν hi hD hd ρ hy (v := v) (by omega)
    (Int.natCast_nonneg _) h₀
  have hx₁ := move_diagonal hν hi hD hd ρ hy (v := a) (j := 1)
    (by decide) (by omega) (by simpa [a,axisReflection] using (hv.2 1).1)
    (Int.natCast_nonneg _) h₁
  have hx₂ := move_diagonal hν hi hD hd ρ hy (v := b) (j := 2)
    (by decide) (by omega) (by simpa [b,a,diagonalReflection,axisReflection] using (hv.2 2).1)
    (Int.natCast_nonneg _) h₂
  rw [he] at hx₂
  change fourPoint ν 0 0 v (-y) ≤ fourPoint ν 0 0 a (-y) + _ at hx₀
  change fourPoint ν 0 0 a (-y) ≤ fourPoint ν 0 0 b (-y) + _ at hx₁
  linarith only [hx₀,hx₁,hx₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Axis
