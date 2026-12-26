module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Defect.Strict.Positive
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Defect.Strict.Local

/-! Strictness of the collision coefficient. Start with two disjoint
probability bumps. Localization preserves a fixed fraction of their
positive defect at every smaller scale. Compactness of the two balls
then provides a pair of distinct limiting centers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical Filter MeasureTheory Metric QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt isUnitBumpAt_unitBumpTest)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {x y : Point 2} {b : ℕ → ℝ}

private theorem moving_bumps {p : ℕ → RealTest} {w : ℕ → Point 2} {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 x))
    (hp : ∀ n, IsUnitBumpAt (p n) (w n) (r n)) : Concentrates p x := by
  have ht : Tendsto (fun n => r n + dist (w n) x) atTop (𝓝 0) := by
    simpa only [add_zero] using hr.add (tendsto_iff_dist_tendsto_zero.mp hw)
  refine Split.concentrates_of_bumps ht fun n =>
    ⟨(hp n).nonneg, (hp n).mass, fun v hv => mem_closedBall.mpr ?_⟩
  exact (dist_triangle v (w n) x).trans
    (add_le_add (mem_closedBall.mp ((hp n).support hv)) le_rfl)

private theorem bump_ne {f : RealTest} {r : ℝ} (hf : IsUnitBumpAt f x r) : f ≠ 0 := by
  intro he
  have hm := hf.mass
  simp [he] at hm

/-- The diagonal defect tends to the complementary coefficient on
every pair of concentrating probability windows. -/
theorem CollisionLaw.defect_limit (hb : CollisionLaw μ Δ b) (hu : UnitCovariance μ Δ)
    (hxy : x ≠ y) {f g : ℕ → RealTest} (hf : Concentrates f x) (hg : Concentrates g y) :
    Tendsto (fun n => defect μ (f n) (f n) (g n) (g n)) atTop
      (𝓝 ((2 - b 2) * powerKernel Δ x y ^ 2)) := by
  have hp : Tendsto (fun n => (moment μ [f n] [g n]).re) atTop (𝓝 (powerKernel Δ x y)) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp
      (pair_tendsto_of_concentrates hu hxy hf hg)
  rw [show (2 - b 2) * powerKernel Δ x y ^ 2 =
    powerKernel Δ x y * powerKernel Δ x y + powerKernel Δ x y * powerKernel Δ x y -
      b 2 * powerKernel Δ x y ^ 2 by ring]
  exact ((hp.mul hp).add (hp.mul hp)).sub (hb.real_limit 2 hxy hf hg)

/-- The four-point coefficient is strictly below the sum of the two
Gaussian pairings. No pointwise regularity of a four-point kernel enters. -/
theorem CollisionLaw.two_lt_two (hb : CollisionLaw μ Δ b) (h : Input ν S z μ Δ)
    (hu : UnitCovariance μ Δ) : b 2 < 2 := by
  let R := dist (0 : Point 2) 1 / 4
  have hd := dist_pos.mpr (zero_ne_one : (0 : Point 2) ≠ 1)
  have hR : 0 < R := div_pos hd (by norm_num)
  have hf := isUnitBumpAt_unitBumpTest (0 : Point 2) R hR
  have hg := isUnitBumpAt_unitBumpTest (1 : Point 2) R hR
  have hs := h.defect_double_strict ⟨hf.hasCompactSupport, hf.nonneg⟩ (bump_ne hf)
    ⟨hg.hasCompactSupport, hg.nonneg⟩ (bump_ne hg)
  let r := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose a d p q ha hd' hp hq hl using fun n : ℕ =>
    Defect.select_pair h hf hg hs (show 0 < r n by unfold r; positivity)
  obtain ⟨⟨x,y⟩, ⟨hx,hy⟩, k, hk, ht⟩ :=
    ((isCompact_closedBall (0 : Point 2) R).prod (isCompact_closedBall 1 R)).tendsto_subseq
      (x := fun n => (a n, d n)) (fun n => ⟨ha n, hd' n⟩)
  have hxy : x ≠ y := by
    intro he
    subst y
    have hn := (dist_triangle_left (0 : Point 2) 1 x).trans
      (add_le_add (mem_closedBall.mp hx) (mem_closedBall.mp hy))
    unfold R at hn
    linarith only [hd, hn]
  have hleft : Concentrates (p ∘ k) x :=
    moving_bumps (hr.comp hk.tendsto_atTop) ht.fst_nhds (fun n => hp (k n))
  have hright : Concentrates (q ∘ k) y :=
    moving_bumps (hr.comp hk.tendsto_atTop) ht.snd_nhds (fun n => hq (k n))
  have hpos := (div_pos hs (by norm_num : (0 : ℝ) < 16)).trans_le
    (ge_of_tendsto' (hb.defect_limit hu hxy hleft hright) fun n => hl (k n))
  exact sub_pos.mp (pos_of_mul_pos_left hpos (sq_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
