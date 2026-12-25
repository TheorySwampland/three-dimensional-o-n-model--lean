module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Window
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Partition

/-! An ordinary label averaged over a collar is, up to a Laplacian which reads nothing, the
sum of its contractions with the points of the word, of the small remainders `remnant` and
of the distant remainder `far`, item 5 of the survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space laplacian)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n L L' R : ℕ} {ε δ M d : ℝ} {x u : Space} {c : Fin n → Space} {s : Bool} {W : List Piece}

/-- Readings are additive over a finite family of windows. -/
theorem read_wave_family {ι : Type*} (S : Finset ι) (f : ι → Space → ℝ) (s : Bool) (L : ℕ)
    (W : List Piece) (R : ℕ) : read i j ν (.wave s L (fun x => ∑ k ∈ S, f k x) :: W) R =
      ∑ k ∈ S, read i j ν (.wave s L (f k) :: W) R := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h := read_wave_smul (i := i) (j := j) (ν := ν) s L 0 (fun _ => 0) W R
    simpa only [Finset.sum_empty,zero_mul] using h
  | insert k S hk ih =>
    simp only [Finset.sum_insert hk]
    rw [read_wave_add,ih]

/-- The kernel cut off at the points of the word and at the radius `M`. -/
def split (δ ε M : ℝ) (u : Space) (c : Fin n → Space) (y : Space) : ℝ :=
  cap M (y - 0) * source δ (y - u) + (-1) * ∑ k, cap ε (y - c k) * source δ (y - u)

theorem contDiff_split (hδ : 0 < δ) : ContDiff ℝ 2 (split δ ε M u c) :=
  ((contDiff_shift (contDiff_cap M) 0).mul (contDiff_kernel hδ u)).add
    (contDiff_const.mul (ContDiff.sum fun k _ =>
      (contDiff_shift (contDiff_cap ε) (c k)).mul (contDiff_kernel hδ u)))

/-- The collar in terms of the other windows. -/
theorem collar_split (hδ : 0 < δ) (x : Space) : collar δ (x - u) + far δ M u x =
    -(4 * Real.pi)⁻¹ * laplacian (split δ ε M u c) x +
      ∑ k, (source δ (c k - u) * well ε (x - c k) + remnant δ ε u (c k) x) := by
  have h1 (k : Fin n) : ContDiff ℝ 2 fun y => cap ε (y - c k) * source δ (y - u) :=
    (contDiff_shift (contDiff_cap ε) (c k)).mul (contDiff_kernel hδ u)
  have h2 (k : Fin n) : laplacian (fun y => cap ε (y - c k) * source δ (y - u)) x =
      laplacian (fun y => cap ε (y - c k) * (source δ (y - u) + -source δ (c k - u) * 1)) x +
        source δ (c k - u) * laplacian (cap ε) (x - c k) := by
    rw [← laplacian_translate,← Tensor.laplacian_add_mul
      ((contDiff_shift (contDiff_cap ε) (c k)).mul ((contDiff_kernel hδ u).add contDiff_const))
      (contDiff_shift (contDiff_cap ε) (c k))]
    congr 1
    funext y
    ring
  have h3 : laplacian (split δ ε M u c) x =
      laplacian (fun y => cap M (y - 0) * source δ (y - u)) x +
        (-1) * ∑ k, laplacian (fun y => cap ε (y - c k) * source δ (y - u)) x := by
    rw [← Tensor.laplacian_sum h1]
    exact Tensor.laplacian_add_mul
      ((contDiff_shift (contDiff_cap M) 0).mul (contDiff_kernel hδ u)) (ContDiff.sum fun k _ => h1 k) _ _
  rw [h3,far]
  simp only [h2,well,remnant]
  rw [mul_add,Finset.mul_sum,Finset.mul_sum]
  have h4 : ∑ k, (source δ (c k - u) * (-(4 * Real.pi)⁻¹ * laplacian (cap ε) (x - c k)) +
      -(4 * Real.pi)⁻¹ * laplacian (fun y => cap ε (y - c k) *
        (source δ (y - u) + -source δ (c k - u) * 1)) x) =
      -∑ k, -(4 * Real.pi)⁻¹ * (-1 * (laplacian (fun y => cap ε (y - c k) *
        (source δ (y - u) + -source δ (c k - u) * 1)) x +
          source δ (c k - u) * laplacian (cap ε) (x - c k))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h4]
  ring

/-- The support of the test function avoids the points. -/
theorem split_region (hε : 0 < ε) (hM : 0 < M)
    (hc : ∀ k, closedBall (c k) (3 / 2 * ε) ⊆ closedBall 0 M)
    (hd : ∀ k l, k ≠ l → Disjoint (closedBall (c k) (3 / 2 * ε)) (closedBall (c l) (3 / 2 * ε))) :
    tsupport (split δ ε M u c) ⊆ closedBall 0 (3 / 2 * M) ∧
      ∀ k, tsupport (split δ ε M u c) ⊆ {x | ε ≤ ‖x - c k‖} := by
  have hz (k : Fin n) (y : Space) (hy : y ∉ closedBall (c k) (3 / 2 * ε)) : cap ε (y - c k) = 0 := by
    rw [mem_closedBall,dist_eq_norm,not_le] at hy
    exact cap_zero hε hy.le
  constructor
  · refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    by_contra h
    refine hy ?_
    have h1 : 3 / 2 * M < ‖y‖ := by rwa [mem_closedBall_zero_iff,not_le] at h
    have h2 (k : Fin n) : cap ε (y - c k) = 0 := hz k y fun hk => by
      have := mem_closedBall_zero_iff.mp (hc k hk)
      linarith
    simp only [split,h2,sub_zero,cap_zero hM h1.le,zero_mul,Finset.sum_const_zero,mul_zero,add_zero]
  · intro k
    refine closure_minimal (fun y hy => ?_) (isClosed_le continuous_const (continuous_shift_norm _))
    by_contra h
    refine hy ?_
    have h1 : ‖y - c k‖ < ε := not_le.mp h
    have h2 : y ∈ closedBall (c k) (3 / 2 * ε) := by
      rw [mem_closedBall,dist_eq_norm]
      linarith
    have h3 : cap M (y - 0) = 1 := by
      rw [sub_zero]
      exact cap_one hM (mem_closedBall_zero_iff.mp (hc k h2))
    simp only [split]
    rw [Finset.sum_eq_single k (fun l _ hl => by
      rw [hz l y fun h4 => disjoint_left.mp (hd l k hl) h4 h2,zero_mul]) (by simp),
      cap_one hε h1.le,h3]
    ring

/-- The reading of the collar. -/
theorem Null.split (hn : Null i j ν) (hW : Clear W) (hδ : 0 < δ) (hε : 0 < ε) (hM : 0 < M)
    (hL' : 3 / 2 * M < L') (hc : ∀ k, closedBall (c k) (3 / 2 * ε) ⊆ closedBall 0 M)
    (hd : ∀ k l, k ≠ l → Disjoint (closedBall (c k) (3 / 2 * ε)) (closedBall (c l) (3 / 2 * ε)))
    (hr : ∀ b ∈ W, ∃ k, b.region ⊆ ball (c k) ε) (hu : closedBall u (3 / 2 * δ) ⊆ ball 0 L)
    (hu' : closedBall u (3 / 2 * δ) ⊆ ball 0 L') (hs : ∀ k, ‖c k‖ + 2 * ε < L)
    (hs' : ∀ k, ‖c k‖ + 2 * ε < L') :
    Tendsto (fun R => read i j ν (.wave s L (fun x => collar δ (x - u)) :: W) R +
      read i j ν (.wave s L' (far δ M u) :: W) R -
        ∑ k, (source δ (c k - u) * read i j ν (.well s L ε (c k) :: W) R +
          read i j ν (.wave s L' (remnant δ ε u (c k)) :: W) R)) atTop (𝓝 0) := by
  obtain ⟨h1,h2⟩ := split_region (δ := δ) (u := u) hε hM hc hd
  have h3 : tsupport (Chain.split δ ε M u c) ⊆ ball 0 L' :=
    h1.trans (closedBall_subset_ball hL')
  have h4 := (hn W s L' _ hW (contDiff_split (ε := ε) (M := M) (u := u) (c := c) hδ)
    (.of_support_subset_isCompact (isCompact_closedBall 0 (3 / 2 * M))
      ((subset_tsupport _).trans h1)) h3 fun b hb => by
        obtain ⟨k,hk⟩ := hr b hb
        refine disjoint_left.mpr fun x hx hxb => ?_
        have h5 : ε ≤ ‖x - c k‖ := h2 k hx
        have h6 := hk hxb
        rw [mem_ball,dist_eq_norm] at h6
        linarith).const_mul (-(4 * Real.pi)⁻¹)
  rw [mul_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  have h5 : read i j ν (.wave s L (fun x => collar δ (x - u)) :: W) R =
      read i j ν (.wave s L' (fun x => collar δ (x - u)) :: W) R :=
    read_wave_box hR ((collar_region hδ u).trans hu) ((collar_region hδ u).trans hu') s W
  have h6 (k : Fin n) : read i j ν (.well s L ε (c k) :: W) R =
      read i j ν (.wave s L' (fun x => well ε (x - c k)) :: W) R := by
    have h7 {K : ℕ} (hK : ‖c k‖ + 2 * ε < K) : tsupport (fun x => well ε (x - c k)) ⊆ ball 0 K :=
      fun x hx => by
        rw [mem_ball_zero_iff]
        have h1 := (well_region hε (c k) hx).2
        have h2 := norm_le_norm_sub_add x (c k)
        linarith
    exact read_wave_box hR (h7 (hs k)) (h7 (hs' k)) s W
  rw [h5,← read_wave_add]
  simp only [h6,collar_split (ε := ε) (c := c) hδ]
  rw [read_wave_add,read_wave_smul,read_wave_family]
  simp only [read_wave_add,read_wave_smul]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
