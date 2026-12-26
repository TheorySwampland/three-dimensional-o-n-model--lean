module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box.Geometry

/-! Compare the two copies of the core with a mixed pair. The second
test only needs a lower bound for its total mass on the patch and
need not be positive on the core of the first test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample

variable {i b : ℕ} {o : Site} {c C K : ℝ} {F : Weights}

theorem gain_pos (hc : 0 < c) (hK : 0 < K) : 0 < gain c K := by
  unfold gain
  positivity

theorem mix_lower (hc : 0 < c) (hK : 0 < K) (hf : Packet i b o c C F)
    {A : Site → Site → ℝ} (ha : Control (patch i b o) A K) :
    gain c K / (Box.vol i)^2 * Uniform (core i o) A ≤ mix (patch i b o) F A := by
  let B (u : Site) := ∑ w ∈ patch i b o, F 1 w * A u w
  have hn (u : Site) : 0 ≤ B u :=
    Finset.sum_nonneg fun w _ => mul_nonneg (hf.nonneg 1 w) (ha.1 u w)
  have ht (u : Site) (hu : u ∈ core i o) (v : Site) (hv : v ∈ core i o) :
      c * A u v ≤ K * (B u + B v) := by
    refine (mul_le_mul_of_nonneg_right hf.second (ha.1 u v)).trans ?_
    rw [Finset.sum_mul]
    unfold B
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw => ?_
    rw [← mul_add, mul_left_comm K]
    exact mul_le_mul_of_nonneg_left (ha.2.2 u (hf.inside hu) v (hf.inside hv) w hw)
      (hf.nonneg 1 w)
  let T := ∑ u ∈ core i o, B u
  have hT : 0 ≤ T := Finset.sum_nonneg fun u _ => hn u
  have hs : c * Uniform (core i o) A ≤ K * ((core i o).card * T + (core i o).card * T) := by
    have h := Finset.sum_le_sum fun u hu => Finset.sum_le_sum (ht u hu)
    simpa only [Uniform, T, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul] using h
  have hcard : ((core i o).card : ℝ) ≤ 343 * Box.vol i :=
    (Nat.cast_le.mpr Finset.card_image_le).trans (Box.card i)
  have hsize := mul_le_mul_of_nonneg_right hcard hT
  have htotal : c * Uniform (core i o) A ≤ 2 * 343 * K * Box.vol i * T :=
    hs.trans ((mul_le_mul_of_nonneg_left (add_le_add hsize hsize) hK.le).trans_eq (by ring))
  have hv := Box.vol_pos i
  calc
    _ = c / (2*343*K*(Box.vol i)^2) * (c * Uniform (core i o) A) := by
      unfold gain
      field_simp
    _ ≤ c / (2*343*K*(Box.vol i)^2) * (2 * 343 * K * Box.vol i * T) :=
      mul_le_mul_of_nonneg_left htotal (by positivity)
    _ = c / Box.vol i * T := by field_simp
    _ ≤ ∑ u ∈ core i o, F 0 u * B u := by
      unfold T
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_right (hf.lower u hu) (hn u)
    _ ≤ ∑ u ∈ patch i b o, F 0 u * B u :=
      Finset.sum_le_sum_of_subset_of_nonneg hf.inside
        (fun u _ _ => mul_nonneg (hf.nonneg 0 u) (hn u))
    _ = _ := by simp only [mix, B, Finset.mul_sum, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample
