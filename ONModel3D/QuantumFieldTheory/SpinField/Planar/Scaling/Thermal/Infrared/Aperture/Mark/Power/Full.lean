module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power.Expense

/-! Uniform high moments of the full occupation time for two fixed
ordinary endpoints in the same free box, including coincident endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power

open Filter
open scoped Topology InnerProductSpace

open NonGaussian Bridge Bridge.Arm Bridge.Chain
open StatisticalMechanics.PhaseDiagram MeasureTheory
open Threshold (axial)
open Qualification (amplitude)
open Relative.Weak (Spaced)
open Dipole.Label (Far)
open scoped ENNReal Classical

variable {N D m l r v i j n k : ℕ} {B : Finset Site} {o : Site}
    {C : ℝ} (τ : Length.Band)
local notation "ν" => XY.freeState τ
local notation "G" => Clock.graph τ N


open Length (g)
open Record.Contact (clock)

variable {A : ℝ}


open Relative (block)

theorem recursive (hr : Adaptive.Record ν (3/2) A v) (hD : 0 < D) (hC : 0 ≤ C)
    (h : Mark.Label.Double ν m D C) (hm : 7 ≤ m) (ho : Odd m)
    (hd : D+2 ≤ 2^k) {P : ℝ} (hp : rate A C (n+k+1) m ≤ P)
    (a b : ↥(box N)) :
    Recursive (field N) (Marked.law G 1 a b) a.val b.val (box N)
      m n (k+2) v P (estimate τ m v a.val b.val) := by
  intro i hi hv o hB
  have hR : D * 2^(i-k) + 2 * 2^(i-k) ≤ (2:ℕ)^i := by
    rw [← add_mul]
    exact (Nat.mul_le_mul_right _ hd).trans_eq (by rw [← pow_add,Nat.add_sub_of_le (by omega)])
  have hn := Length.Return.Active.band τ
  refine ⟨_,?_,apart τ hD hC ho h hB (by positivity) hR a b,?_⟩
  · exact mul_nonneg (mul_nonneg hC (pow_nonneg (mul_nonneg (by norm_num)
      (hn.amplitude_pos _).le) _)) (add_nonneg (hn.axial_nonneg _) (hn.twoPoint_nonneg _))
  have he : n + (i+1) = i-k + (n+k+1) := by omega
  rw [he] at hv ⊢
  exact (expense τ hr hC (by omega : 3 ≤ m) (by omega) hv a.val b.val).trans
    (mul_le_mul_of_nonneg_right hp (mul_nonneg (factor_pos ..).le (estimate_pos ..).le))

theorem uniform (hA : 1 ≤ A) (hm : 7 ≤ m) (ho : Odd m) :
    ∃ U > (0:ℝ), ∀ τ : Length.Band, ∀ v : ℕ,
      Adaptive.Record (XY.freeState τ) (3/2) A v → ∀ N, ∀ a b : ↥(box N),
        ∀ i ≤ v, ∀ o, block o i ⊆ box N →
          (field N).power (Marked.law (Clock.graph τ N) 1 a b) (block o i) m ≤
            U * (factor m i * estimate τ m v a.val b.val) := by
  obtain ⟨D,C,hD,hC,h⟩ := Mark.Label.together m
  obtain ⟨n,hn,hs⟩ := stride hm
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (D+2) (show 1 < (2:ℕ) by decide)
  have hC' := zero_lt_one.trans_le hC
  have hA' := zero_lt_one.trans_le hA
  let P := max (rate A C (n+k+1) m) ((A/floor)^m)
  have hp : 0 < P := (rate_pos hA' hC' _ _).trans_le (le_max_left ..)
  let U := max ((((2:ℝ)^(n+(k+2)))^3)^m * P) (2 * (4^m * P))
  have hu : 4^m * P ≤ U/2 := (le_div_iff₀' (by norm_num)).mpr (le_max_right ..)
  refine ⟨U,by unfold U; positivity,fun b v hv N x y i hi o hB => ?_⟩
  have hh : Mark.Label.Double (XY.freeState b) m D C := (h (Length.Return.Active.band b)).2.2
  have he := (estimate_pos b m v x.val y.val).le
  let _ := Marked.law_finite (Clock.graph b N) x y zero_le_one
  exact bound (by omega) hn hs hp.le he (le_max_left ..) hu
    ((initial b hv x y m).trans (mul_le_mul_of_nonneg_right (le_max_right ..) he))
    (recursive b hv hD hC'.le hh hm ho hk.le (le_max_left ..) x y) hi hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power
end
