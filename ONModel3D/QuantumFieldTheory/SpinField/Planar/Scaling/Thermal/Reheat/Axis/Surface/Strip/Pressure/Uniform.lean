module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Pressure.Jump
public import ONModel3D.StatisticalMechanics.Cylinder.Excess.Telescope
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Torus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common doubling bound gives uniform convergence of the periodic pressures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Pressure

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Cylinder
open Length (Band)
open Planar.Recovery.Plane.Pressure (cubePrism)
open Planar.Recovery.Plane.Pressure.Grid (twice)
open scoped InnerProductSpace Topology

variable (β : Band)

private theorem torus_reindex {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] (e : A ≃+ B) (p : Site →+ A) :
    torusPartition 2 (β : ℝ) p = torusPartition 2 (β : ℝ) (e.toAddMonoidHom.comp p) := by
  unfold torusPartition
  rw [← integral_spinProduct_reindex e.toEquiv (torusWeight (β : ℝ) p)]
  apply integral_congr_ae
  filter_upwards with z
  unfold torusWeight torusEnergy
  apply congrArg (fun v : ℝ => Real.exp ((β : ℝ) * v))
  change (∑ x : A, ∑ i : Fin 3, ⟪(z (e x)).val,(z (e (x + p (Pi.single i 1)))).val⟫_ℝ) =
    ∑ y : B, ∑ i : Fin 3, ⟪(z y).val,(z (y + e (p (Pi.single i 1)))).val⟫_ℝ
  simp only [map_add]
  exact Equiv.sum_comp e.toEquiv
    (fun y => ∑ i : Fin 3, ⟪(z y).val,(z (y + e (p (Pi.single i 1)))).val⟫_ℝ)

/-- The full XY partition function on a cubic torus equals the spectral
partition function of the periodic cylinder with the same side lengths. -/
theorem partition_spectral (L : ℕ+) (hL : Even L.val) (h4 : 4 ≤ L.val) :
    partition β (Threshold.project ⟨L.val,hL,h4⟩) Finset.univ =
      Spectral.partition 2 L (β : ℝ) L.val := by
  let S : Threshold.Side := ⟨L.val,hL,h4⟩
  let _ : NeZero L.val := Threshold.sideNeZero S
  have h := torus_reindex β (cubePrism S) (Threshold.project S)
  change torusPartition 2 (β : ℝ) (Threshold.project S) =
    torusPartition 2 (β : ℝ) (FixedCenter.Large.prismMap L.val L.val) at h
  rw [partition_full]
  exact h.trans (Cylinder.Periodic.partition 2 L (Length.in_band β.property).1.le ((by decide : 2 ≤ 4).trans h4)).symm

/-- The doubling jump has a constant absolute bound for every even
side of length at least 32. -/
theorem jump_abs_bound {K : ℝ} (hK : 0 ≤ K) (hc : Comparisons β K)
    (L : ℕ+) (hL : Even L.val) (h32 : 32 ≤ L.val) :
    |Excess.jump 2 L (β : ℝ)| ≤ 8*(64:ℝ)^3*K := by
  have h4 : 4 ≤ L.val := by omega
  have hdouble : Even (2*L : ℕ+).val := by
    change Even (2*L.val)
    exact even_two_mul _
  have h4' : 4 ≤ (2*L : ℕ+).val := by
    change 4 ≤ 2*L.val
    omega
  let S : Threshold.Side := ⟨L.val,hL,h4⟩
  have hb := jump_bound hK hc S h32
  have hv : value β (Threshold.project S) Finset.univ =
      Real.log (Spectral.partition 2 L (β : ℝ) L.val) :=
    congrArg Real.log (partition_spectral β L hL h4)
  have hv' : value β (Threshold.project (twice S)) Finset.univ =
      Real.log (Spectral.partition 2 (2*L) (β : ℝ) (2*L).val) :=
    congrArg Real.log (partition_spectral β (2*L) hdouble h4')
  rw [hv,hv'] at hb
  have hmono := Excess.pressure_le 2 (Length.in_band β.property).1.le hL hdouble
    (show 2*L.val ≤ (2*L : ℕ+).val from le_rfl)
  unfold Excess.pressure at hmono
  have hcross := (div_le_div_iff₀
    (pow_pos (Shape.width_pos (2*L)) 3) (pow_pos (Shape.width_pos L) 3)).mp hmono
  rw [Excess.twice_val] at hcross
  have hj : Excess.jump 2 L (β : ℝ) ≤ 0 := by
    unfold Excess.jump
    apply sub_nonpos.mpr
    apply (mul_le_mul_iff_right₀ (pow_pos (Shape.width_pos L) 3)).mp
    convert hcross using 1 <;> ring
  rw [abs_of_nonpos hj]
  unfold Excess.jump
  linarith only [hb]

theorem bounded_jump : ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ+, Even L.val → 32 ≤ L.val →
    ∀ β : Band, |Excess.jump 2 L β| ≤ C := by
  obtain ⟨K,hK,hc⟩ := comparisons
  exact ⟨8*(64:ℝ)^3*K,by positivity,fun L he h β => jump_abs_bound β hK (hc β) L he h⟩

theorem input : Skew.Input 2 β (Excess.bulk 2 β) := by
  obtain ⟨C,_,hc⟩ := bounded_jump
  apply Excess.input_of_jump (Length.in_band β.property).1.le
  have hd : Tendsto (fun L : ℕ+ => C/(L.val:ℝ)) Shape.widths (𝓝 0) :=
    tendsto_const_nhds.div_atTop Skew.width_limit
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ hd)
  filter_upwards [Shape.even,Skew.width_limit.eventually_ge_atTop 32] with L he h
  rw [Function.comp_apply,abs_div,abs_of_pos (Shape.width_pos L)]
  exact div_le_div_of_nonneg_right (hc L he (by exact_mod_cast h) β) (Shape.width_pos L).le

/-- The threshold in the pressure error is common to the entire band. -/
theorem uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in Shape.widths, ∀ β : Band, Excess.pressure 2 L β ≤ Excess.bulk 2 β + ε/(L.val:ℝ)^2 := by
  obtain ⟨C,_,hc⟩ := bounded_jump
  have hd : Tendsto (fun L : ℕ+ => C/(L.val:ℝ)) Shape.widths (𝓝 0) :=
    tendsto_const_nhds.div_atTop Skew.width_limit
  have he : ∀ᶠ R in Shape.widths, ∀ β : Band, Excess.adjust 2 R β ε ≤ Excess.adjust 2 (2*R) β ε := by
    filter_upwards [Shape.even,Skew.width_limit.eventually_ge_atTop 32,
      hd.eventually_le_const (show 0 < 6*ε by positivity)] with R he h h₁ β
    have h₂ : |Excess.jump 2 R β/R.val| ≤ 6*ε := by
      rw [abs_div, abs_of_pos (Shape.width_pos R)]
      exact (div_le_div_of_nonneg_right (hc R he (by exact_mod_cast h) β) (Shape.width_pos R).le).trans h₁
    rw [← sub_nonneg, Excess.adjust_diff]
    exact div_nonneg (neg_le_iff_add_nonneg.mp (abs_le.mp h₂).1) (by positivity)
  obtain ⟨R,hR⟩ := eventually_atTop.mp (Shape.eventually_width.mp he)
  filter_upwards [Shape.even,(eventually_ge_atTop R).filter_mono Shape.widths_le] with L hL hl β
  have hlow : Excess.adjust 2 L β ε ≤ Excess.bulk 2 β := by
    refine le_csInf ⟨_,L,hL,rfl⟩ ?_
    rintro _ ⟨J,hJ,rfl⟩
    exact Excess.all_lower (Length.in_band β.property).1.le hε
      (fun l hl' he => hR l (hl.trans hl') he β) hL hJ
  exact sub_le_iff_le_add.mp hlow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Pressure
end
