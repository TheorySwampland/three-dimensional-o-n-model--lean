module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Near
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Expansion

/-! The retained frequencies of the alternating table read a function on a
box. Summed over the half periods, their total weight is bounded by the
volume of a wave packet, center/predict.md, equation (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

variable {l k w : ℕ}

/-- The transform on a box in the coordinates adapted to the layers. -/
def reading (w : ℕ) (a b c : ℤ) (U : ℤ → ℤ → ℤ → ℂ) (α' α ν : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ico a (a + (2*w : ℕ)), ∑ s ∈ Finset.Ico b (b+w), ∑ z ∈ Finset.Ico c (c+w),
    U n s z * (phase (z * α') * (phase (s * α) * phase (n * ν)))

def boxEnergy (w : ℕ) (a b c : ℤ) (U : ℤ → ℤ → ℤ → ℂ) : ℝ :=
  ∑ n ∈ Finset.Ico a (a + (2*w : ℕ)), ∑ s ∈ Finset.Ico b (b+w), ∑ z ∈ Finset.Ico c (c+w),
    ‖U n s z‖^2

/-- The weighted squares at all retained harmonics. -/
def harvest (l k w : ℕ) (a b c : ℤ) (U : ℤ → ℤ → ℤ → ℂ) (L L' K : ℕ) : ℝ :=
  ∑ h ∈ rungs l, ∑ e : Bool, ((h:ℝ)^2)⁻¹ * if h ≤ L then
    ∑ J ∈ (Finset.Icc 1 (2*k)).filter (Close h L K),
      ∑ h' ∈ rungs l, ∑ e' : Bool, ((h':ℝ)^2)⁻¹ * if h' ≤ L' then
        ‖reading w a b c U (sgn e' * rung h' L') (sgn e * rung h L)
          (sgn e * rung J K - sgn e * rung h L / 2)‖^2 else 0
  else 0

theorem harvest_nonneg (a b c : ℤ) (U : ℤ → ℤ → ℤ → ℂ) (L L' K : ℕ) :
    0 ≤ harvest l k w a b c U L L' K := by
  refine Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun e _ => mul_nonneg (by positivity) ?_
  split_ifs
  · refine Finset.sum_nonneg fun J _ => Finset.sum_nonneg fun h' _ =>
      Finset.sum_nonneg fun e' _ => mul_nonneg (by positivity) ?_
    split_ifs
    · positivity
    · exact le_rfl
  · exact le_rfl

theorem harvest_outer (hl : 0 < l) (hw : w + 1 ≤ l^2) (a b c : ℤ) (U : ℤ → ℤ → ℤ → ℂ)
    (α ν : ℝ) :
    ∑ L' ∈ Finset.Ico l (2*l), ∑ h' ∈ rungs l, ∑ e' : Bool, ((h':ℝ)^2)⁻¹ *
      (if h' ≤ L' then ‖reading w a b c U (sgn e' * rung h' L') α ν‖^2 else 0) ≤
        1344 * l^2 * ∑ z ∈ Finset.Ico c (c+w), ‖∑ n ∈ Finset.Ico a (a + (2*w : ℕ)),
          ∑ s ∈ Finset.Ico b (b+w), U n s z * (phase (s * α) * phase (n * ν))‖^2 := by
  let V (z : ℤ) : ℂ := ∑ n ∈ Finset.Ico a (a + (2*w : ℕ)), ∑ s ∈ Finset.Ico b (b+w),
    U n s z * (phase (s * α) * phase (n * ν))
  refine le_trans (le_of_eq ?_) (sum_scales hl hw V c)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.mul_sum,scales,Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun L' _ => ?_
  split_ifs
  · congr 2
    rw [reading]
    simp only [V,Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun z _ => ?_
    ring
  · rfl

/-- The total weight over all half periods at the given scales. -/
theorem sum_harvest (hl : 0 < l) (hk : 0 < k) (hlk : l ≤ k) (hw : w + 1 ≤ l^2) (a b c : ℤ)
    (U : ℤ → ℤ → ℤ → ℂ) :
    ∑ L ∈ Finset.Ico l (2*l), ∑ L' ∈ Finset.Ico l (2*l), ∑ K ∈ Finset.Ico k (2*k),
      harvest l k w a b c U L L' K ≤
        1972518912 * k^2 * l^4 * (1 + Real.log (2*l)) * boxEnergy w a b c U := by
  let A := Finset.Ico l (2*l)
  let B := Finset.Ico k (2*k)
  let N := Finset.Ico a (a + (2*w : ℕ))
  let S := Finset.Ico b (b+w)
  let Z := Finset.Ico c (c+w)
  let G (h : ℕ) (e : Bool) (L K J : ℕ) (z : ℤ) : ℝ := ‖∑ n ∈ N, ∑ s ∈ S, U n s z *
    (phase (s * (sgn e * rung h L)) * phase (n * (sgn e * rung J K - sgn e * rung h L / 2)))‖^2
  have h1 : ∑ L ∈ A, ∑ L' ∈ A, ∑ K ∈ B, harvest l k w a b c U L L' K ≤
      ∑ L ∈ A, ∑ h ∈ rungs l, ∑ e : Bool, ((h:ℝ)^2)⁻¹ * if h ≤ L then
        ∑ K ∈ B, ∑ J ∈ (Finset.Icc 1 (2*k)).filter (Close h L K),
          1344 * l^2 * ∑ z ∈ Z, G h e L K J z else 0 := by
    refine Finset.sum_le_sum fun L _ => ?_
    have hs : ∑ L' ∈ A, ∑ K ∈ B, harvest l k w a b c U L L' K =
        ∑ h ∈ rungs l, ∑ e : Bool, ((h:ℝ)^2)⁻¹ * if h ≤ L then
          ∑ K ∈ B, ∑ J ∈ (Finset.Icc 1 (2*k)).filter (Close h L K), ∑ L' ∈ A,
            ∑ h' ∈ rungs l, ∑ e' : Bool, ((h':ℝ)^2)⁻¹ * (if h' ≤ L' then
              ‖reading w a b c U (sgn e' * rung h' L') (sgn e * rung h L)
                (sgn e * rung J K - sgn e * rung h L / 2)‖^2 else 0) else 0 := by
      unfold harvest
      calc
        _ = ∑ h ∈ rungs l, ∑ e : Bool, ∑ L' ∈ A, ∑ K ∈ B, ((h:ℝ)^2)⁻¹ * (if h ≤ L then
            ∑ J ∈ (Finset.Icc 1 (2*k)).filter (Close h L K),
              ∑ h' ∈ rungs l, ∑ e' : Bool, ((h':ℝ)^2)⁻¹ * (if h' ≤ L' then
                ‖reading w a b c U (sgn e' * rung h' L') (sgn e * rung h L)
                  (sgn e * rung J K - sgn e * rung h L / 2)‖^2 else 0) else 0) := by
          rw [Finset.sum_congr rfl fun L' _ => Finset.sum_comm,Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.sum_congr rfl fun L' _ => Finset.sum_comm,Finset.sum_comm]
        _ = _ := by
          refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun e _ => ?_
          simp only [← Finset.mul_sum]
          congr 1
          split_ifs
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun K _ => Finset.sum_comm
          · simp only [Finset.sum_const_zero]
    rw [hs]
    refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_left ?_ (by positivity)
    split_ifs
    · exact Finset.sum_le_sum fun K _ => Finset.sum_le_sum fun J _ =>
        harvest_outer hl hw a b c U _ _
    · exact le_rfl
  refine h1.trans ?_
  have h2 (z : ℤ) := sum_layers hl hk hlk hw (2*k) (fun n s => U n s z) a b
  have h3 : ∑ L ∈ A, ∑ h ∈ rungs l, ∑ e : Bool, ((h:ℝ)^2)⁻¹ * (if h ≤ L then
        ∑ K ∈ B, ∑ J ∈ (Finset.Icc 1 (2*k)).filter (Close h L K),
          1344 * l^2 * ∑ z ∈ Z, G h e L K J z else 0) =
      1344 * l^2 * ∑ z ∈ Z, ∑ h ∈ rungs l, ∑ e : Bool, ((h:ℝ)^2)⁻¹ * ∑ L ∈ scales l h,
        ∑ K ∈ B, ∑ J ∈ (Finset.Icc 1 (2*k)).filter (Close h L K), G h e L K J z := by
    have e1 : ∑ z ∈ Z, ∑ h ∈ rungs l, ∑ e : Bool, ((h:ℝ)^2)⁻¹ * ∑ L ∈ scales l h,
        ∑ K ∈ B, ∑ J ∈ (Finset.Icc 1 (2*k)).filter (Close h L K), G h e L K J z =
        ∑ h ∈ rungs l, ∑ e : Bool, ((h:ℝ)^2)⁻¹ * ∑ L ∈ scales l h,
          ∑ K ∈ B, ∑ J ∈ (Finset.Icc 1 (2*k)).filter (Close h L K), ∑ z ∈ Z, G h e L K J z := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.mul_sum,Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun K _ => Finset.sum_comm
    rw [e1,Finset.sum_comm,Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm,Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.mul_sum,scales,Finset.sum_filter,mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    split_ifs
    · simp only [Finset.mul_sum]
    · rw [mul_zero]
  rw [h3]
  have h4 := Finset.sum_le_sum fun z (_ : z ∈ Z) => h2 z
  rw [← Finset.mul_sum] at h4
  have h5 : ∑ z ∈ Z, ∑ n ∈ N, ∑ s ∈ S, ‖U n s z‖^2 = boxEnergy w a b c U := by
    rw [Finset.sum_comm,boxEnergy]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_comm
  rw [h5] at h4
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
