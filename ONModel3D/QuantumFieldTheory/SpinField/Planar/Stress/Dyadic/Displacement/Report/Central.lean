module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Seminorm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Bound

/-!
# Central inversion from one tangential sector
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

open Filter

variable {B M q : ℝ}

private theorem part_le (h : WallPower q B r (.axial 0)) (hX : Test r X)
    (i : Fin 3) (hM : 0 < M) (hb : ∀ σ, |X σ| ≤ M) {L : ℕ} (hl : 2*r ≤ L) :
    prediction (X - flip i X) L ≤ bound B q r L (2*M) := by
  rw [← rotate_prediction i]
  refine h _ (rotate_test i (part hX i)) (2*M) (by positivity) ?_ L hl
  intro σ
  change |X (σ ∘ swap i) - X ((σ ∘ swap i) ∘ (Parity.axial i).point)| ≤ _
  rw [two_mul]
  exact (abs_sub ..).trans (add_le_add (hb _) (hb _))

theorem central_wall (h : WallPower q B r (.axial 0)) :
    WallPower q (3*B) r .full := by
  intro X hX M hM hb L hL
  have h0 := flip_test hX 0
  have h1 := flip_test h0 1
  have p₀ := part_le h hX 0 hM hb hL
  have p₁ := part_le h h0 1 hM (fun σ => hb _) hL
  have p₂ := part_le h h1 2 hM (fun σ => hb _) hL
  have b₀ := (part hX 0).bounded
  have b₁ := (part h0 1).bounded
  have b₂ := (part h1 2).bounded
  have he := (prediction_add_le (b₀.add b₁) b₂ L).trans (add_le_add
    ((prediction_add_le b₀ b₁ L).trans (add_le_add p₀ p₁)) p₂)
  rw [← telescoping hX, ← two_smul ℝ, prediction_smul, abs_of_pos (by norm_num : (0:ℝ)<2)] at he
  unfold bound at he ⊢
  linarith only [he]

theorem bounded_of_wall (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    {ε : ℝ} (hε : 0 < ε) (hB : 0 < B)
    (h : ∀ᶠ r in atTop, WallPower (2+ε) B r (.axial 0)) :
    ∃ C : ℝ, 0 < C ∧ OddBounded ν ε C := by
  obtain ⟨C,hC,hbase⟩ := Shell.mirror_bound_of_twist hν ht
  refine ⟨C * (3*B) * (32:ℝ)^(2+ε), by positivity, 32, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with r hp hr X hX hi ho M hM hb s hs
  rcases hM.eq_or_lt with h0 | hM
  · have he : X = 0 := funext fun σ => abs_nonpos_iff.mp ((hb σ).trans_eq h0.symm)
    simp [he, ← h0, mirror]
  have hx : Test r X := ⟨⟨hX.measurable,M,hb⟩,hX.dependsOn, fun O _ => hi O,
    by simpa only [Parity.full_point] using ho⟩
  have hu := central_wall hp X hx M hM hb (s/16) (by omega)
  have hh := hbase (s/16) (by omega) X hX.measurable hX.memLp
    (dependsOn_box_mono (by omega : r ≤ s/16) hX.dependsOn) s (by omega)
  refine (hh.trans (mul_le_mul_of_nonneg_left hu hC.le)).trans ?_
  have hg : (r:ℝ)/((s/16:ℕ):ℝ) ≤ 32*((r:ℝ)/s) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))]
    have hz : (s:ℝ) ≤ 32 * ((s/16:ℕ):ℝ) :=
      by exact_mod_cast (show s ≤ 32*(s/16) by omega)
    exact (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg r)).trans_eq (by ring)
  have hg' := Real.rpow_le_rpow (by positivity) hg (by positivity : (0:ℝ) ≤ 2+ε)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 32) (by positivity)] at hg'
  unfold bound
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg' (by positivity : 0 ≤ 3*B)) hM.le) hC.le).trans_eq (by ring)

/-- The single sector used in the folded-window argument suffices for
the central inversion estimate of the mesh update. -/
theorem gain_of_axial (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hs : Shell.Detects ν) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2) {F : Family}
    (ha : Approximation (.axial 0) F) (hm : Detection ν (2+ε) (.axial 0) F) :
    ∃ A : ℝ, 0 < A ∧ OddGain ν ε A := by
  obtain ⟨A,hA,hc⟩ := control hν ht (by positivity) (by linarith) ha hm
  obtain ⟨B,hB,hb⟩ := wall_power ht hs hA (by positivity) hc
  obtain ⟨_,_,hf⟩ := bounded_of_wall hν ht hε hB hb
  exact hf.gain hν ht hε hε'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
