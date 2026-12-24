module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Comparison

/-! Fixed displacements at remote axial sinks. For an arm coefficient
that already converges along the cofinite filter, the use of
`xy-threshold/separation.md` (4) in `embedding/association/three-shell.md`
(3) only requires one escaping sequence. Use the reflected displacement
bound and the axial lower bound at 5/6 records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
open Critical (spinTwoPoint_displacement spinTwoPoint_decay pointDecayConstant
  pointDecayConstant_pos)
open scoped Topology

variable {β : ℝ} [IsBoundaryPhase β]

private def sink (j : ℕ) : Site := Pi.single 0 (↑(8 * 2 ^ j : ℕ) : ℤ)

private theorem sink_injective : Function.Injective sink := by
  intro i j h
  have he := congrFun h 0
  simp only [sink, Pi.single_eq_same, Nat.cast_inj] at he
  exact (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective (by omega)

private theorem sink_dist (j : ℕ) : 8 * (2 : ℝ) ^ j ≤ dist (sink j) 0 := by
  have h := QFTInfra.LatticeMaximalCorrelation.coord_le_dist_zero (sink j) 0
  have hs : ((sink j 0 : ℤ) : ℝ) = 8 * (2 : ℝ)^j := by
    rw [sink, Pi.single_eq_same]
    push_cast
    rfl
  rw [hs] at h
  exact (le_abs_self _).trans h

private theorem sink_shift_bound {c : ℝ} (hc : 0 < c) {j : ℕ} (x : Site)
    (hd : 10 * dist x 0 ≤ 4 * (2 : ℝ) ^ j)
    (hl : c * (boxSum (XY.freeState β) (2^j) / (2 : ℝ)^(3*j)) ≤
      axial (XY.freeState β) (8 * 2^j)) :
    |spinTwoPoint (XY.freeState β) (sink j + x) /
        spinTwoPoint (XY.freeState β) (sink j) - 1| ≤
      (5 * dist x 0 * pointDecayConstant / c) / ((2 : ℝ) ^ j + 1) := by
  let μ := XY.freeState β
  let M := pointDecayConstant * boxSum μ (2^j) / (2 : ℝ)^(3*j)
  have hM : 0 ≤ M := div_nonneg
    (mul_nonneg pointDecayConstant_pos.le (boxSum_pos free_boundary _).le) (by positivity)
  obtain ⟨hr,hs,_⟩ := reflected (free_boundary (β := β))
  have hup (a : Site) (ha : (↑(2^j : ℕ) : ℝ) ≤ dist a 0) :
      spinTwoPoint μ a ≤ M := by
    have he := spinTwoPoint_decay hr hs (twoPoint_nonneg free_boundary)
      (by positivity : 0 < (2 : ℕ)^j) ha
    rw [Nat.cast_pow, Nat.cast_two, ← pow_mul, mul_comm j] at he
    exact he
  have hd' : 4 * (↑(2^j : ℕ) : ℝ) + 10 * dist x 0 ≤ dist (sink j) 0 := by
    rw [Nat.cast_pow, Nat.cast_two]
    linarith only [hd, sink_dist j]
  have he := spinTwoPoint_displacement hr hs (twoPoint_nonneg free_boundary) hM hup hd'
  have hp := spinTwoPoint_pos (beta_pos (β := β)) (sink j)
  rw [div_sub_one hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp]
  rw [Nat.cast_pow, Nat.cast_two] at he
  refine he.trans ?_
  have hm := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ (5 * dist x 0 * pointDecayConstant / c) / ((2 : ℝ)^j + 1) from
      div_nonneg (div_nonneg (mul_nonneg (by positivity) pointDecayConstant_pos.le) hc.le)
        (by positivity))
  refine le_trans (le_of_eq ?_) hm
  unfold M μ
  field_simp

variable (β) in
/-- The same sequence works for every fixed displacement. No statement
about a prescribed sequence of sinks is used here. -/
theorem boundary_shift_sequence :
    ∃ b : ℕ → Site, Tendsto b atTop cofinite ∧ ∀ x : Site,
      Tendsto (fun n => spinTwoPoint (XY.freeState β) (b n + x) /
        spinTwoPoint (XY.freeState β) (b n)) atTop (𝓝 1) := by
  obtain ⟨j,hj,hrec⟩ := exists_seq_forall_of_frequently (boundary_five_sixths_record β)
  have hu := sink_injective.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at hu
  refine ⟨sink ∘ j, hu.comp hj, fun x => ?_⟩
  obtain ⟨c,hc,hl⟩ := axial_lower_record (free_boundary (β := β)) 8
  have ht : Tendsto (fun n => (2 : ℝ) ^ j n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp hj
  have ht' : Tendsto (fun n => (2 : ℝ) ^ j n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) ht
  have hz := ht'.const_div_atTop (5 * dist x 0 * pointDecayConstant / c)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hj.eventually (eventually_ge_atTop 3),
    ht.eventually (eventually_ge_atTop (10 * dist x 0 / 4)),
    hz.eventually (gt_mem_nhds hε)] with n hn hd he
  rw [Real.dist_eq]
  exact (sink_shift_bound hc x (by linarith only [hd]) (hl _ hn (hrec n))).trans_lt he

theorem exists_shift_sequence :
    ∃ b : ℕ → Site, Tendsto b atTop cofinite ∧ ∀ x : Site,
      Tendsto (fun n => spinTwoPoint (XY.freeState betaChi) (b n + x) /
        spinTwoPoint (XY.freeState betaChi) (b n)) atTop (𝓝 1) :=
  boundary_shift_sequence betaChi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm
end
