module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Major
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Kernel

/-! Second moments on arbitrary sets of times, for the common bound and for the
sum of lost weights. The same tensor and restriction operations apply to both. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset Matrix MeasureTheory Schatten Ladder.Walk

open scoped Kronecker

variable {m n W Ω ι : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} {w : Ω → ℝ} {Z : n → Ω → ℝ}

/-- A weighted second moment. -/
def moment (μ : Measure Ω) (w : Ω → ℝ) (Z : n → Ω → ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j => ∫ ω, w ω * (Z i ω * Z j ω) ∂μ

omit [DecidableEq n] in
theorem moment_pos (hw : Integrable w μ) (h₀ : ∀ ω, 0 ≤ w ω) (hz : ∀ i, Tame μ (Z i)) :
    (moment μ w Z).PosSemidef := by
  simpa only [moment,div_one] using (kernel_mean hw h₀ zero_le_one hz).posSemidef (fun i : n => i)

omit [DecidableEq n] in
theorem moment_dot (hw : Integrable w μ) (hz : ∀ i, Tame μ (Z i)) (x : n → ℝ) :
    x ⬝ᵥ moment μ w Z *ᵥ x = ∫ ω, w ω * (∑ i, x i * Z i ω)^2 ∂μ := by
  have hi (i j) : Integrable (fun ω => w ω * (Z i ω * Z j ω)) μ :=
    ((hz i).mul (hz j)).integrable hw
  have he (ω) : w ω * (∑ i, x i * Z i ω)^2 =
      ∑ i, ∑ j, x i * x j * (w ω * (Z i ω * Z j ω)) := by
    rw [sq,sum_mul_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp only [moment,dotProduct,mulVec,Matrix.of_apply,mul_sum,he]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hi i j).const_mul _]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hi i j).const_mul _]
  exact sum_congr rfl fun j _ => by rw [integral_const_mul]; ring

omit [DecidableEq n] in
theorem moment_sum (hw : Integrable w μ) (h₀ : ∀ ω, 0 ≤ w ω) (s : Finset ι)
    {Y : ι → n → Ω → ℝ} (hy : ∀ i ∈ s, ∀ x, Tame μ (Y i x)) :
    Below (moment μ w fun x ω => ∑ i ∈ s, Y i x ω)
      ((#s:ℝ) • ∑ i ∈ s, moment μ w (Y i)) := by
  have h := (posSemidef_sum s fun i hi => moment_pos hw h₀ (hy i hi)).smul
    (Nat.cast_nonneg (α := ℝ) #s)
  have hy' (x) : Tame μ (fun ω => ∑ i ∈ s, Y i x ω) := tame_sum s fun i hi => hy i hi x
  refine (below_iff (moment_pos hw h₀ hy').isHermitian h.isHermitian).mpr fun x => ?_
  rw [moment_dot hw hy',smul_mulVec,dotProduct_smul,smul_eq_mul,sum_mulVec,dotProduct_sum,
    sum_congr rfl fun i hi => moment_dot hw (hy i hi) x]
  have int {V : n → Ω → ℝ} (hv : ∀ j, Tame μ (V j)) :
      Integrable (fun ω => w ω * (∑ j, x j * V j ω)^2) μ := by
    have ht := tame_sum (μ := μ) univ fun j _ => (Tame.const (x j)).mul (hv j)
    simpa only [sq] using (ht.mul ht).integrable hw
  have h₁ := fun i hi => int (hy i hi)
  rw [← integral_finsetSum s h₁,← integral_const_mul]
  refine integral_mono (int hy') ((integrable_finsetSum s h₁).const_mul _) fun ω => ?_
  simp only [mul_sum]
  rw [sum_comm (s := univ),← mul_sum,← mul_sum,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (h₀ ω)
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) fun i => ∑ j, x j * Y i j ω

omit [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] in
theorem moment_mul (μ : Measure Ω) (w : Ω → ℝ) (x : m → ℝ) (Z : n → Ω → ℝ) :
    moment μ w (fun i : m × n => fun ω => x i.1 * Z i.2 ω) =
      vecMulVec x x ⊗ₖ moment μ w Z := by
  ext a b
  simp only [moment,Matrix.of_apply,kroneckerMap_apply,vecMulVec_apply]
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ω => by ring)

omit [DecidableEq n] [Fintype n] in
theorem moment_pull (μ : Measure Ω) (w : Ω → ℝ) (e : m → n) (f : m → ℝ) (Z : n → Ω → ℝ) :
    moment μ w (fun i ω => f i * Z (e i) ω) =
      (diagonal f)ᵀ * (moment μ w Z).submatrix e e * diagonal f := by
  ext i j
  rw [diagonal_transpose,mul_diagonal,diagonal_mul,submatrix_apply]
  simp only [moment,Matrix.of_apply]
  rw [← integral_const_mul,← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun ω => by ring)

variable {u : W → Ω → ℝ} {family : Finset W → Prop} {X : W → n → Ω → ℝ} {a b : ℝ}

/-- Positive integrable weights, without any mass normalization. -/
structure Weight (μ : Measure Ω) (u : W → Ω → ℝ) : Prop where
  int : ∀ t, Integrable (u t) μ
  pos : ∀ t ω, 0 ≤ u t ω

/-- A common upper bound on sums over the given family of sets of times. -/
def Tube (μ : Measure Ω) (u : W → Ω → ℝ) (family : Finset W → Prop)
    (X : W → n → Ω → ℝ) (a : ℝ) : Prop :=
  0 ≤ a ∧ (∀ t i, Tame μ (X t i)) ∧ ∃ C : Matrix n n ℝ, C.PosSemidef ∧
    Schatten.norm (7/2) C ≤ a^2 ∧ ∀ s, family s → Below (∑ t ∈ s, moment μ (u t) (X t)) C

theorem Tube.mono (h : Tube μ u family X a) (hab : a ≤ b) : Tube μ u family X b := by
  obtain ⟨ha,hX,C,hC,h₁,h₂⟩ := h
  exact ⟨ha.trans hab,hX,C,hC,h₁.trans (pow_le_pow_left₀ ha hab 2),h₂⟩

theorem Tube.sum (hw : Weight μ u) (I : Finset ι) {Y : ι → W → n → Ω → ℝ} (ha : 0 ≤ a)
    (hy : ∀ i ∈ I, Tube μ u family (Y i) a) :
    Tube μ u family (fun t j ω => ∑ i ∈ I, Y i t j ω) (#I * a) := by
  choose! C hC hn hs using fun i hi => (hy i hi).2.2
  refine ⟨by positivity,fun t j => tame_sum I fun i hi => (hy i hi).2.1 t j,
    (#I:ℝ) • ∑ i ∈ I, C i,(posSemidef_sum _ hC).smul (Nat.cast_nonneg _),?_,fun s h => ?_⟩
  · rw [Schatten.norm_smul (by norm_num),abs_of_nonneg (Nat.cast_nonneg _)]
    refine (mul_le_mul_of_nonneg_left
      ((norm_sum_le (by norm_num) _ _).trans (sum_le_sum hn)) (Nat.cast_nonneg _)).trans_eq ?_
    rw [sum_const,nsmul_eq_mul]
    ring
  refine (Below.sum (s := s) fun t _ => moment_sum (hw.int t) (hw.pos t) I
    (Y := fun i => Y i t) fun i hi => (hy i hi).2.1 t).trans ?_
  rw [← smul_sum,sum_comm]
  exact (Below.sum fun i hi => hs i hi s h).smul (Nat.cast_nonneg _)

theorem Tube.pull (h : Tube μ u family X a) (e : m → n) (he : Function.Injective e)
    {f : m → ℝ} (hf : ∀ i, |f i| ≤ 1) :
    Tube μ u family (fun t i ω => f i * X t (e i) ω) a := by
  obtain ⟨ha,hX,C,hC,h₁,h₂⟩ := h
  refine ⟨ha,fun t i => (Tame.const _).mul (hX t _),
    (diagonal f)ᵀ * C.submatrix e e * diagonal f,
    (hC.submatrix e).conjTranspose_mul_mul_same (diagonal f),
    (norm_sandwich_le (by norm_num) (diagonal_le hf) _).trans
      ((norm_part_le (by norm_num) _ he he).trans h₁),fun s hs => ?_⟩
  have h₃ := (sub_le (f := e) (h₂ s hs)).conj (diagonal f)
  have h₄ : (∑ t ∈ s, moment μ (u t) (X t)).submatrix e e =
      ∑ t ∈ s, (moment μ (u t) (X t)).submatrix e e := by
    ext
    simp only [submatrix_apply,Matrix.sum_apply]
  rw [h₄,Matrix.mul_sum,Matrix.sum_mul] at h₃
  simp only [moment_pull]
  exact h₃

theorem Tube.prod (h : Tube μ u family X a) (hw : Weight μ u)
    {Y : W → m → ℝ} (hy : Major Y b) :
    Tube μ u family (fun t (i : m × n) ω => Y t i.1 * X t i.2 ω) (b*a) := by
  obtain ⟨ha,hX,C,hC,h₁,h₂⟩ := h
  obtain ⟨hb,D,hD,h₃,h₄⟩ := hy
  refine ⟨mul_nonneg hb ha,fun t i => (Tame.const _).mul (hX t _),D ⊗ₖ C,hD.kronecker hC,
    ?_,fun s hs => ?_⟩
  · rw [mul_pow]
    exact (norm_tensor_le (by norm_num) hD hC).trans
      (mul_le_mul h₃ h₁ (norm_nonneg _ _) (sq_nonneg _))
  have h₅ (t) := moment_pos (hw.int t) (hw.pos t) (hX t)
  have h₆ : ∑ t ∈ s, D ⊗ₖ moment μ (u t) (X t) =
      D ⊗ₖ (∑ t ∈ s, moment μ (u t) (X t)) := by
    ext
    simp only [kroneckerMap_apply,Matrix.sum_apply,mul_sum]
  simp only [moment_mul]
  refine (Below.sum (s := s) fun t _ => tensor_le (outer_pos _) (h₅ t) (h₄ t)
    (Below.refl _)).trans ?_
  rw [h₆]
  exact tensor_le hD hC (Below.refl _) (h₂ s hs)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
