module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Higher.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Mark.Estimate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Mark.Placement
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Mark.Estimate

/-! The centered bond can be placed at all distances, charging
the thermal unit at the smaller of the two scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Higher

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Critical Stress Finset
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open Detect (gibbsAverage freeCube Row)
open NonGaussian (betaChi)
open Dose.Prediction (Clear Apart)
open Insertion (Products walls walls_bounded walls_depends average_translate)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Truncate (high Strong high_nonneg high_pow high_le_one high_wall)

variable {β : ℝ} {S R r : ℕ} {l : Observable → ℝ} {N C : ℝ}


open Heat (cosine)
open Heat.Angle (placement)
open Length.Weak (level level_pos)
open NonGaussian.Bridge.Arm (readCharge)
open Mark (gap triple centers edge shift_edge local_edge gap_eq double)
open Heated.Insertion (Base centered)
open Heated.Insertion.Difference (frozen frozen_pos)
open scoped BigOperators

set_option maxHeartbeats 500000 in
theorem marked : ∃ C > (0:ℝ),
    ∀ β ν, Row β ν → ∀ (R r : ℕ) (N : ℝ), 0 < R → 2 ≤ r →
      (2*r:ℝ) * m β ≤ 1 → 0 ≤ N →
      ∀ p, 0 < readCharge ν p → Reader β R (outer ν p) → Strong β 128 (outer ν p) R N →
      ∀ u v z, triple R r u v z → ∀ j : Fin 3,
        (𝔼 x : ↥(box r), 𝔼 y : ↥(box r), |gap ν p z j (dipole (u+x.val) (v+y.val))|)^2 ≤
          C * outer ν p (bondValue 2 (z,j)) * high β 128 (centered ν j) (2*r+1) * N *
            (level β r ^ 2)^4 := by
  obtain ⟨A,D,hA,hD,ha⟩ := separated
  refine ⟨A*D^2,by positivity,?_⟩
  intro β ν hν R r N hR hr hm hN p hp hl hb u v z hz j
  have h := ha β ν hν R r N hR hr hm hN p hp hl hb Bool (centers u v z)
    id hz (edge 0 j) (local_edge j) (∫ τ, bondValue 2 (0,j) τ ∂ν.toMeasure)
  have he : cosine (edge z j) = bondValue 2 (z,j) := Heat.cosine_bond (z,j)
  have he' : cosine (edge 0 j) = bondValue 2 (0,j) := Heat.cosine_bond (0,j)
  simp only [show centers u v z none = z from rfl,shift_edge,he,he',double,
    ← gap_eq,Fintype.card_bool] at h
  let G := fun x : Slots Bool r => |gap ν p z j (dipole (u+(x true).val) (v+(x false).val))|
  have hmean : (𝔼 x : ↥(box r), 𝔼 y : ↥(box r),
      |gap ν p z j (dipole (u+x.val) (v+y.val))|) = 𝔼 w, G w := by
    rw [expect_comm]
    exact (Panel.expect_pair (fun d : ↥(box r) × ↥(box r) =>
      |gap ν p z j (dipole (u+d.2.val) (v+d.1.val))|)).symm.trans
      (Fintype.expect_equiv (Equiv.boolArrowEquivProd _).symm _ G (fun _ => rfl))
  have hcard : (Fintype.card (Slots Bool r):ℝ) = (box r).card ^ 2 := by
    simp [Slots]
  have hpos : 0 < ((box r).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨0,mem_box_norm.mpr (by simp)⟩)
  rw [hmean,Fintype.expect_eq_sum_div_card,hcard,div_pow,div_le_iff₀ (by positivity)]
  refine h.trans_eq ?_
  unfold centered
  ring

theorem estimate {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {hS : IsRawField S}
    (b : Base ν S hS f) :
    ∃ C > (0:ℝ), ∀ n r L : ℕ, 0 < n → 2 ≤ r → 0 < L →
      ∀ μ, Row (temperature betaChi (Unit.T ν) n 1) μ →
      (2*r:ℝ) * m (temperature betaChi (Unit.T ν) n 1) ≤ 1 →
      ∀ p N, 0 < readCharge μ p → 0 < N →
        Reader (temperature betaChi (Unit.T ν) n 1) L (outer μ p) →
        Strong (temperature betaChi (Unit.T ν) n 1) 128 (outer μ p) L N →
        ∀ u v z, triple L r u v z → ∀ j : Fin 3,
          let w := (level (temperature betaChi (Unit.T ν) n 1) r)⁻¹
          let P := frozen ν n (2*r+1)
          (𝔼 x : ↥(box r), 𝔼 y : ↥(box r),
            |Mark.discrepancy μ p w P N z j (u+x.val) (v+y.val)|)^2 ≤
              C * (outer μ p (bondValue 2 (z,j)) / (P*N)) := by
  obtain ⟨A,hA,ht⟩ := marked
  obtain ⟨B,hB,hb⟩ := Ground.high_bond b
  refine ⟨A*B,by positivity,?_⟩
  intro n r L hn hr hL μ hμ hm p N hp hN hl hu u v z hz j w P
  let β := temperature betaChi (Unit.T ν) n 1
  have hv := level_pos (Length.in_band hμ.band) (show 0 < r by omega)
  have hw : 0 < w := inv_pos.mpr hv
  have hP : 0 < P := Unit.p_pos b.free _
  have ha : w^2 * level β r ^ 2 ≤ 1 := by
    rw [← mul_pow,show w * level β r = 1 from inv_mul_cancel₀ hv.ne',one_pow]
  have hc := hb n hn 1 ⟨zero_le_one,le_rfl⟩ μ hμ j (2*r+1) (by omega)
  have hs := ht β μ hμ L r N hL hr hm hN.le p hp hl hu u v z hz j
  have h₀ : 0 ≤ outer μ p (bondValue 2 (z,j)) := by
    rw [← Heat.cosine_bond (z,j)]
    exact outer_nonneg hμ hp _
  simp only [Mark.discrepancy,abs_div,abs_mul,abs_of_pos (pow_pos hw 4),abs_of_pos (mul_pos hP hN),
    ← expect_div,← mul_expect]
  simpa only [one_pow,mul_one] using Mark.scalar hw hP hN hA hB ha hc hs h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Higher
end
