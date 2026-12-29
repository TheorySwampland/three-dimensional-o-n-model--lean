module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient.Grid
import NonzeroQFT.AngularVolume
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The spatial cutoff away from the box faces

For almost every configuration the contributing cells eventually
agree with the continuum cutoff. The exceptional set also excludes
all coincident variable points and hits on given fixed positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient.Grid

open Critical NonGaussian MeasureTheory QFTInfra.Foundation Filter
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Dose.Forest
open scoped Topology
variable {M n k : ℕ} {X : Config 2 k} {u v : ℕ → ℕ}

open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open Stress (position)

theorem generic (M : ℕ) (X : Config 2 k) :
    ∀ᵐ Y : Config 2 n, Function.Injective Y ∧ (∀ i l, Y i ≠ X l) ∧
      (∀ i, ‖Y i‖ ≠ (M:ℝ)+1) ∧ (∀ i, ‖Y i‖ ≠ (M:ℝ)+2) := by
  have hs (r : ℝ) : ∀ᵐ Y : Config 2 n, ∀ i, ‖Y i‖ ≠ r := by
    refine ae_all_iff.mpr fun i => ?_
    have h := measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume (0 : Point 2) r)
    filter_upwards [(Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n => (volume : Measure (Point 2))) i).ae h] with Y hy
    exact fun he => hy (Metric.mem_sphere.mpr ((dist_zero_right _).trans he))
  have hx : ∀ᵐ Y : Config 2 n, ∀ i l, Y i ≠ X l :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun l =>
      Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure (Point 2))) i (X l)
  filter_upwards [ae_injective_config n,hx,hs (M+1),hs (M+2)] with Y hy h₁ h₂ h₃
  exact ⟨hy,h₁,h₂,h₃⟩

theorem box_iff {R : ℕ} (hR : 0 < R) (x : Site) :
    x ∈ box ((M+1)*R) ↔ ‖position (reciprocal R hR) x‖ ≤ (M:ℝ)+1 := by
  rw [mem_box_norm,pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _),
    pi_norm_le_iff_of_nonneg (by positivity)]
  apply forall_congr'
  intro j
  simp only [position,norm_mul,Real.norm_eq_abs,abs_of_pos (reciprocal R hR).property]
  change _ ↔ (R:ℝ)⁻¹ * |(x j : ℝ)| ≤ _
  rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr hR),← Real.norm_eq_abs]
  simp only [Int.norm_cast_real,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm]

def bonds (hu : ∀ i, 0 < u i) (i : ℕ) (j : Fin n → Fin 3) (Y : Config 2 n) :
    Fin n → LatticeBond :=
  fun l => (Collision.cell (reciprocal (u i) (hu i)) (Y l),j l)

theorem stable (hu : ∀ i, 0 < u i) (htu : Tendsto u atTop atTop)
    {Y : Config 2 n} (hy : ∀ i, ‖Y i‖ ≠ (M:ℝ)+2) (j : Fin n → Fin 3) :
    ∀ᶠ i in atTop, bonds hu i j Y ∈ positions (Fin n) (M+1) (u i) ↔
      ∀ l, ‖Y l‖ ≤ (M:ℝ)+2 := by
  let a i := reciprocal (u i) (hu i)
  have hq : Vanishing a := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp htu)
  have ha := NonGaussian.Ratio.tendsto_atBot_of_vanishing hq
  have hv (l) : ∀ᶠ i in atTop,
      (bonds hu i j Y l) ∈ domain (M+1) (u i) ↔ ‖Y l‖ ≤ (M:ℝ)+2 := by
    have hl := ((Collision.tendsto_rounded (Y l)).comp ha).norm
    have eq : ((M+1:ℕ):ℝ) + 1 = (M:ℝ)+2 := by push_cast; ring
    have hh (i) : bonds hu i j Y l ∈ domain (M+1) (u i) ↔
        ‖Collision.rounded (a i) (Y l)‖ ≤ (M:ℝ)+2 := by
      simp only [domain,bonds,Finset.mem_product,Finset.mem_univ,and_true,box_iff (hu i),eq]
      rfl
    rcases (hy l).lt_or_gt with h|h
    · filter_upwards [hl.eventually_lt_const h] with i hi
      exact (hh i).trans (iff_of_true hi.le h.le)
    filter_upwards [hl.eventually_const_lt h] with i hi
    exact (hh i).trans (iff_of_false hi.not_ge h.not_ge)
  filter_upwards [eventually_all.mpr hv] with i hi
  exact Fintype.mem_piFinset.trans (forall_congr' hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient.Grid
end
