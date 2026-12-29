module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Detector.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Induct
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-!
# One uniform forest constant at fixed magnetic spacing

Select the finite prediction scale before the configuration and the
number of labels. The packing parameter can then be chosen from this
scale and the minimum magnetic separation alone.
-/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest

open Filter MeasureTheory Critical NonGaussian
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Thermal.Dose.Forest
open Thermal.Dose.Cumulant (mark)
open Thermal.Dose.Induction (fee fee_pos)
open Stress.Fixed.Construction.WallGate (cost_inner)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {k : ℕ} {C d : ℝ}

theorem calibrated (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hb : Bond.Recovers ν hS p) (hc : 0 < C) (hf : Dose.Transport.Flow ν k C)
    (M : ℕ) (hd : 0 < d) (hd' : d ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ R : ℕ in atTop, ∀ {I : Type} [Fintype I] [DecidableEq I]
      (x : I → LatticeBond) (q : I → Prop) [DecidablePred q] (f : I → Fin 2),
      (∀ i l, ¬q i → ¬q l → i ≠ l → d * R ≤ gap (x i) (x l)) →
        Envelope R 12 (11/4) A x
          (∫ σ, colour ν (Unit.T ν) M R 12 x q f Finset.univ σ ∂ν.toMeasure) := by
  obtain ⟨W,hW⟩ := hb.control hν hp Current.bounded_twist
  obtain ⟨c,hc',hcost⟩ := cost_inner Current.bounded_twist
  have hw := eventually_atTop.mpr ⟨2,hcost⟩
  have hs := hb.onClusters hν hp
  obtain ⟨m,hm,_,hwall,H,hH,hsharp⟩ := Dose.Transport.sharp hν hS hp hs
    (fun _ he => he.2) hW hc' hw hc hf M 12 (by decide)
  have hm' : 0 < m := by omega
  have ha : (0:ℝ) ≤ 11/4 := by norm_num
  have hloc : ∀ᶠ R in atTop, Dose.Prediction.Local ν (Unit.T ν) M R 12 m (11/4) (H*W) := by
    filter_upwards [eventually_gt_atTop 0,hsharp] with R hR hr
    exact hr.local hν hR ha hm' hH hW
  obtain ⟨⟨E,hE,hlow⟩,_⟩ := Dose.Induction.twelve hν hS hp hs (fun _ he => he.2)
    hc' hw hm' (mul_nonneg hH (zero_le_one.trans hW.one)) hloc
  obtain ⟨U,hU,hpoint⟩ := Dose.Transport.point hν
  let D := max 1 (max (c*H*W) (U*W))
  let B := 64 * (m:ℝ)
  have hB : 1 ≤ B := by unfold B; linarith only [(show (2:ℝ) ≤ m by exact_mod_cast hm)]
  let η := (d/2) / (B+2)^(2*12)
  have hη : 0 < η := by unfold η; positivity
  have ht : (B+2)^(2*12) * η < 1 := by
    unfold η
    rw [mul_div_cancel₀ _ (by positivity)]
    linarith only [hd']
  have hy : (B+2)^12 * η < d := by
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith only [hB] : 1 ≤ B+2)
        (by decide : 12 ≤ 2*12)) hη.le).trans_lt ?_
    unfold η
    rw [mul_div_cancel₀ _ (by positivity)]
    exact half_lt_self hd
  have hD : 1 ≤ D := le_max_left ..
  refine ⟨max (E * mark 1 (11/4) η) (fee m η (11/4) D),
    (fee_pos _ _ _ (zero_lt_one.trans_le hD)).trans_le (le_max_right ..),?_⟩
  filter_upwards [eventually_gt_atTop 0,hsharp,hlow] with R hR hr hl
  intro I _ _ x q _ f hsep
  exact bound hν hR hm' ha hc' hH (zero_le_one.trans hU) hD
    ((le_max_left ..).trans (le_max_right ..)) ((le_max_right ..).trans (le_max_right ..))
    hW hr (hpoint M R 12 hR) hwall hE hl (by decide) hB le_rfl hη ht hy q f hsep

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest
