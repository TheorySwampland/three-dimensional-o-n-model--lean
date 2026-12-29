module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Grid.Continuous
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Grid.Continuous
public import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.Abel

/-! Subtract the proposed affine approximation before telescoping
the lattice values. Each step then measures only the local variation
of the next limiting difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Grid

open Filter Finset Metric Set
open scoped Topology

variable {I E : Type} [DecidableEq I] [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def gradient (b : ℕ) (F : ℕ → (I → ℤ) → E) (w : List I) (x : I → ℝ) : (I → ℝ) →L[ℝ] E :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (limit b F (i :: w) x)

theorem gradient_apply (b : ℕ) (F : ℕ → (I → ℤ) → E) (w : List I) (x v : I → ℝ) :
    gradient b F w x v = ∑ i, v i • limit b F (i :: w) x := by
  simp only [gradient,_root_.sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]

theorem gradient_single (b : ℕ) (F : ℕ → (I → ℤ) → E) (w : List I) (x : I → ℝ) (i : I) :
    gradient b F w x (Pi.single i 1) = limit b F (i :: w) x := by
  rw [gradient_apply,sum_eq_single_of_mem i (mem_univ _)]
  · simp only [Pi.single_eq_same,one_smul]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,zero_smul]

omit [Fintype I] in
private theorem point_axis (b k : ℕ) (z : I → ℤ) (i : I) :
    point b k (z+axis i)-point b k z = mesh b k • Pi.single i (1:ℝ) := by
  funext j
  simp only [point,mesh,Pi.sub_apply,Pi.add_apply,Int.cast_add,add_div,add_sub_cancel_left,
    Pi.smul_apply,smul_eq_mul,axis]
  by_cases h : j = i
  · subst j
    simp [one_div]
  · simp [Pi.single_eq_of_ne h]

private theorem normalized_affine_error {b : ℕ} (hb : 0 < b) (k : ℕ)
    (F : ℕ → (I → ℤ) → E) (w : List I) (x : I → ℝ) (u v : I → ℤ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i z, Between u v z →
      ‖normalized b k (F k) (i :: w) z-limit b F (i :: w) x‖ ≤ ε) :
    ‖normalized b k (F k) w v-normalized b k (F k) w u-
      gradient b F w x (point b k v-point b k u)‖ ≤
        (ε*(Fintype.card I:ℝ))*dist (point b k v) (point b k u) := by
  let D := gradient b F w x
  let G (z : I → ℤ) := normalized b k (F k) w z-D (point b k z)
  have hc (i : I) (z : I → ℤ) (hz : Between u v z) :
      ‖fwdDiff (axis i) G z‖ ≤ mesh b k*ε := by
    have e : fwdDiff (axis i) G z =
        fwdDiff (axis i) (normalized b k (F k) w) z-D (point b k (z+axis i)-point b k z) := by
      simp only [G,fwdDiff,map_sub]
      abel
    rw [e,normalized_forward hb,point_axis,map_smul]
    rw [show D (Pi.single i 1) = limit b F (i :: w) x from gradient_single ..]
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (mesh_pos hb k).le]
    exact mul_le_mul_of_nonneg_left (h i z hz) (mesh_pos hb k).le
  have ht := norm_sub_le_of_axis_norm G u v (mul_nonneg (mesh_pos hb k).le hε)
    (fun i z hz _ => hc i z hz)
  have hg : G v-G u =
      normalized b k (F k) w v-normalized b k (F k) w u-D (point b k v-point b k u) := by
    simp only [G,map_sub]
    abel
  rw [hg] at ht
  rw [point_dist hb]
  exact ht.trans_eq (by ring)

variable [CompleteSpace E]

theorem limit_hasFDerivAt {b : ℕ} (hb : 1 < b) {U : Set (I → ℝ)} (hU : IsOpen U)
    {F : ℕ → (I → ℤ) → E} (hF : Estimates b U F) (w : List I) {x : I → ℝ} (hx : x ∈ U) :
    HasFDerivAt (limit b F w) (gradient b F w x) x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  let δ := ε/((Fintype.card I:ℝ)+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδ' : δ*(Fintype.card I:ℝ) ≤ ε := by
    have h : 0 < (Fintype.card I:ℝ)+1 := by positivity
    dsimp only [δ]
    rw [div_mul_eq_mul_div₀,div_le_iff₀ h]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le
  have hnear (i : I) : ∀ᶠ y in 𝓝 x, ‖limit b F (i :: w) y-limit b F (i :: w) x‖ < δ/2 := by
    have hh := ((limit_continuousOn hb hU hF (i :: w) x hx).continuousAt (hU.mem_nhds hx)).tendsto
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hh (δ/2) (half_pos hδ)
  have hmem : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
  have hnear' := hmem.and ((eventually_all_finset (univ : Finset I)).mpr (fun i _ => hnear i))
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hnear'
  let R := r/3
  have hR : 0 < R := div_pos hr (by norm_num)
  have hball' (y : I → ℝ) (hy : y ∈ closedBall x (2*R)) :
      y ∈ U ∧ ∀ i, ‖limit b F (i :: w) y-limit b F (i :: w) x‖ < δ/2 := by
    have hdist : dist y x < r := (mem_closedBall.mp hy).trans_lt (by dsimp only [R]; linarith only [hr])
    obtain ⟨hmem,hclose⟩ := hball hdist
    exact ⟨hmem,fun i => hclose i (mem_univ i)⟩
  have hsub : closedBall x (2*R) ⊆ U := fun _ hy => (hball' _ hy).1
  have hb₀ : 0 < b := zero_lt_one.trans hb
  have hclose : ∀ᶠ y in 𝓝 x, y ∈ closedBall x (R/2) := closedBall_mem_nhds x (half_pos hR)
  refine hclose.mono fun y hy => ?_
  have hsample (i : I) := Metric.tendstoUniformlyOn_iff.mp
    (sample_uniform hb hF (i :: w) hR hsub) (δ/2) (half_pos hδ)
  have hmesh := ((tendsto_mesh hb).eventually_lt_const (half_pos hR)).mono fun _ h => h.le
  have happrox : ∀ᶠ k in atTop,
      ‖sample b F w k y-sample b F w k x-
        gradient b F w x (point b k (snap b k y)-point b k (snap b k x))‖ ≤
        (δ*(Fintype.card I:ℝ))*dist (point b k (snap b k y)) (point b k (snap b k x)) := by
    filter_upwards [(eventually_all_finset (univ : Finset I)).mpr (fun i _ => hsample i),hmesh] with k hk hm
    have hn : 2*(R/2)=R := by ring
    have hx' : point b k (snap b k x) ∈ closedBall x R := by
      rw [← hn]
      exact snap_mem_double_ball hb₀ (mem_closedBall_self (half_pos hR).le) hm
    have hy' : point b k (snap b k y) ∈ closedBall x R := by
      rw [← hn]
      exact snap_mem_double_ball hb₀ hy hm
    refine normalized_affine_error hb₀ k F w x _ _ hδ.le ?_
    intro i z hz
    have hsite := point_mem_closedBall hz hR.le hx' hy'
    have hsite' : point b k z ∈ closedBall x (2*R) :=
      closedBall_subset_closedBall (by linarith only [hR]) hsite
    have hv := (hball' _ hsite').2 i
    have hh := (hk i (mem_univ _) (point b k z) hsite).le
    rw [dist_comm,dist_eq_norm,sample,snap_point hb₀] at hh
    have htri : ‖normalized b k (F k) (i :: w) z-limit b F (i :: w) x‖ ≤
        ‖normalized b k (F k) (i :: w) z-limit b F (i :: w) (point b k z)‖+
        ‖limit b F (i :: w) (point b k z)-limit b F (i :: w) x‖ := by
      simpa only [dist_eq_norm] using dist_triangle
        (normalized b k (F k) (i :: w) z) (limit b F (i :: w) (point b k z)) (limit b F (i :: w) x)
    exact htri.trans ((add_le_add hh hv.le).trans_eq (by ring))
  have hyU : y ∈ U := hsub (closedBall_subset_closedBall (by linarith only [hR]) hy)
  have hT := (sample_tendsto hb hU hF w hyU).sub (sample_tendsto hb hU hF w hx)
  have hpos := (point_snap_tendsto hb y).sub (point_snap_tendsto hb x)
  have hgrad := ((gradient b F w x).continuous.tendsto (y-x)).comp hpos
  have hdist := ((point_snap_tendsto hb y).dist (point_snap_tendsto hb x)).const_mul (δ*(Fintype.card I:ℝ))
  have hl := le_of_tendsto_of_tendsto (hT.sub hgrad).norm hdist happrox
  rw [dist_eq_norm] at hl
  exact hl.trans (mul_le_mul_of_nonneg_right hδ' (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Grid
end
