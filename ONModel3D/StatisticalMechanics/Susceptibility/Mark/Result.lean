module

public import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Small
public import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Table
public import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Transverse

/-! The two marked moments for the open-path cost and the fully transverse
four-point moment for the remaining current. See disorder/stiff (3)–(4),
disorder/slice (4) and disorder/gap (8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark

open LeeYang MvPolynomial
open FixedCenter.Large.Projection

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) {f : V → ℝ}

theorem tagged_eq (f : V → ℝ) (a b x y : V) :
    mean (A.action f) (fun σ => ((σ a).val A.i * (σ b).val A.i -
      (σ a).val A.k * (σ b).val A.k) * ((σ x).val A.j * (σ y).val A.j)) =
      read A f (pairing A.i A.k a b * (X (x,A.j) * X (y,A.j))) := by
  rw [read_apply]
  exact congrArg _ (funext fun σ => by simp [pairing])

/-- The sharper first estimate of disorder/stiff (3) for three and four components. -/
theorem tagged_small (h4 : N.val ≤ 4) (hf : 0 ≤ f) (a b x y : V) :
    mean (A.action f) (fun σ => ((σ a).val A.i * (σ b).val A.i -
      (σ a).val A.k * (σ b).val A.k) * ((σ x).val A.j * (σ y).val A.j)) ∈
      Set.Icc 0 (A.m f a * A.m f b * A.T f x y) := by
  rw [tagged_eq]
  exact ⟨tagged_nonneg A hf a b x y, small A h4 hf a b x y⟩

theorem large (h5 : 5 ≤ N.val) (hf : 0 ≤ f) (a b x y : V) :
    read A f (pairing A.i A.k a b * (X (x,A.j) * X (y,A.j))) ≤
      9 / 2 * (A.m f a + A.m f x) * (A.m f b + A.m f y) *
        (A.T f a b + A.T f a y + A.T f x b + A.T f x y) := by
  obtain ⟨l,hl⟩ := extra_exists A h5
  let d (z : V) : V → ℝ := Pi.single z 1
  have hd (z : V) : 0 ≤ d z := by
    intro w
    simp only [d, Pi.single_apply]
    exact ite_nonneg zero_le_one le_rfl
  have hm := marked_mono A hl hf (hd a) (hd b) (hd x) (hd y)
    (le_add_of_nonneg_right (hd x)) (le_add_of_nonneg_right (hd y))
    (le_add_of_nonneg_left (hd a)) (le_add_of_nonneg_left (hd b))
  have hb := hm.trans (table_le A hl hf (add_nonneg (hd a) (hd x)) (add_nonneg (hd b) (hd y)))
  simp only [marked, d, leg_add, leg_single, add_mul, mul_add, map_add, read_T, read_m] at hb
  rw [pairing]
  exact hb.trans_eq (by ring)

/-- The two marked edges have endpoint pairs (a,x) and (b,y). The bound
uses only the four kernel entries crossing between the pairs. -/
theorem tagged (hf : 0 ≤ f) (a b x y : V) :
    mean (A.action f) (fun σ => ((σ a).val A.i * (σ b).val A.i -
      (σ a).val A.k * (σ b).val A.k) * ((σ x).val A.j * (σ y).val A.j)) ∈
      Set.Icc 0 (9 / 2 * (A.m f a + A.m f x) * (A.m f b + A.m f y) *
        (A.T f a b + A.T f a y + A.T f x b + A.T f x y)) := by
  rw [tagged_eq]
  refine ⟨tagged_nonneg A hf a b x y, ?_⟩
  rcases le_or_gt N.val 4 with h4 | h5
  · refine (small A h4 hf a b x y).trans ?_
    have hm := Probe.m_nonneg A hf
    have ht := Probe.T_nonneg A f
    have h0 : 0 ≤ A.T f a b + A.T f a y + A.T f x b :=
      add_nonneg (add_nonneg (ht _ _) (ht _ _)) (ht _ _)
    refine mul_le_mul (mul_le_mul ?_ (le_add_of_nonneg_right (hm y)) (hm b) ?_)
      (le_add_of_nonneg_left h0) (ht x y) ?_
    · linarith only [hm a, hm x]
    · exact mul_nonneg (by norm_num) (add_nonneg (hm _) (hm _))
    · exact mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (hm _) (hm _)))
        (add_nonneg (hm _) (hm _))
  · exact large A h5 hf a b x y

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark
end
