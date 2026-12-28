module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Separated

/-! Finitely supported nonnegative fields on separated sites of a punctured volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

variable {Ω D S T : Finset Site} {a b : Site → ℝ} {C : ℝ} {R : ℕ} {t : ℝ}

theorem cross_uniform (o : ↥Ω) (hD : D ⊆ Ω) (hd : Disjoint S T)
    (hu : Angle.UniformCross Ω S T C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : ∀ x ∉ S, a x = 0) (ht : ∀ x ∉ T, b x = 0) :
    cross (induced betaChi o D) (a+b) a b ≤ C := by
  let f (i : ↥Ω) := a i.val + b i.val
  have hf (i : ↥Ω) : 0 ≤ f i := add_nonneg (ha _) (hb _)
  let M := 1 + ∑ i : ↥Ω, f i
  have hM : 0 < M := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => hf i)
  have hm (i : ↥Ω) : f i ≤ M :=
    (Finset.single_le_sum (f := f) (fun i _ => hf i) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have ha' : values Ω a ≤ Angle.supported Ω S M := by
    intro i
    by_cases hi : i.val ∈ S
    · rw [Angle.supported, ite_eq_left hi]
      exact (le_add_of_nonneg_right (hb i.val)).trans (hm i)
    simp [values, Angle.supported, hi, hs i.val hi]
  have hb' : values Ω b ≤ Angle.supported Ω T M := by
    intro i
    by_cases hi : i.val ∈ T
    · rw [Angle.supported, ite_eq_left hi]
      exact (le_add_of_nonneg_left (ha i.val)).trans (hm i)
    simp [values, Angle.supported, hi, ht i.val hi]
  rw [← Hole.kept_weight o hD, cross_eq]
  exact (Angle.cross_mono _ _ (Hole.kept_nonneg _ _) (Hole.kept_le _ _)
    (values_nonneg ha) (values_nonneg hb) ha' hb'
    (Angle.supported_disjoint M (fun _ hx => Finset.disjoint_left.mp hd hx))).trans (hu M hM)

theorem u_nonneg (R : ℕ) (ht : 0 ≤ t) : 0 ≤ u R t := by
  intro x
  unfold u
  split
  · exact ht
  · exact le_rfl

theorem v_nonneg (R : ℕ) (ht : 0 ≤ t) : 0 ≤ v R t := by
  intro x
  unfold v
  split
  · exact ht
  · exact le_rfl

private theorem outside (hR : 1 ≤ R) {y : Site}
    (hy : y ∈ Pressure.seam R ∪ Pressure.middle R) : y ∉ box (2 * R) := by
  rcases Finset.mem_union.mp hy with hy | hy
  · exact fun h => (Finset.mem_sdiff.mp hy).2
      (Critical.mem_box_norm.mpr ((Critical.mem_box_norm.mp h).trans
        (Nat.cast_le.mpr (by omega : 2*R ≤ 8*R - 1))))
  exact (Finset.mem_sdiff.mp hy).2

theorem separated (hR : 1 ≤ R) {x y : Site}
    (hx : x ∈ Pressure.inner R) (hy : y ∈ Pressure.seam R ∪ Pressure.middle R) :
    (R : ℝ) ≤ ‖y - x‖ := by
  have hx' : ‖x‖ ≤ (R : ℝ) := Critical.mem_box_norm.mp (Finset.mem_inter.mp hx).1
  have hy' : ((2 * R : ℕ) : ℝ) < ‖y‖ :=
    lt_of_not_ge (fun h => outside hR hy (Critical.mem_box_norm.mpr h))
  push_cast at hy'
  have he := norm_add_le (y - x) x
  rw [sub_add_cancel] at he
  linarith

theorem disjoint (hR : 1 ≤ R) :
    Disjoint (Pressure.inner R) (Pressure.seam R ∪ Pressure.middle R) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  have h := separated hR hx hy
  have hpos : 0 < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  exact hpos.not_ge (by simpa only [sub_self, norm_zero] using h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive
end
