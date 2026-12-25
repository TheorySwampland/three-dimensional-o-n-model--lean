module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Clear
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Harnack

/-! The window `well ε`: smoothness, support in the annulus `ε ≤ |x| ≤ 3 ε / 2`, scaling and
its pairing with the Newton kernel. Words with contents at points which are apart are clear. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open QuantumFieldTheory.SpinField.OrderedPhase (Newton.slope)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space laplacian divField)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (continuous_laplacian compact_laplacian)
open scoped Topology

variable {ε : ℝ} {x y p : Space}

theorem contDiff_cap (ε : ℝ) : ContDiff ℝ 2 (cap ε) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))

theorem cap_one (hε : 0 < ε) (h : ‖x‖ ≤ ε) : cap ε x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : ‖x‖ ^ 2 / ε ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith

theorem cap_zero (hε : 0 < ε) (h : 3 / 2 * ε ≤ ‖x‖) : cap ε x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 2 ≤ ‖x‖ ^ 2 / ε ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by positivity) h 2]
  linarith

theorem cap_nonneg (ε : ℝ) (x : Space) : 0 ≤ cap ε x := Real.smoothTransition.nonneg _

theorem cap_le_one (ε : ℝ) (x : Space) : cap ε x ≤ 1 := Real.smoothTransition.le_one _

theorem compact_cap (hε : 0 < ε) : HasCompactSupport (cap ε) :=
  .of_support_subset_isCompact (isCompact_closedBall 0 (3 / 2 * ε)) fun x hx => by
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact hx (cap_zero hε (not_le.mp h).le)

/-- The Laplacian only reads the function near the point. -/
theorem laplacian_congr {f g : Space → ℝ} (h : f =ᶠ[𝓝 x] g) : laplacian f x = laplacian g x := by
  simp only [laplacian,divField]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : Newton.slope f k =ᶠ[𝓝 x] Newton.slope g k :=
    (h.fderiv (𝕜 := ℝ)).mono fun y hy => by simp only [Newton.slope,hy]
  change fderiv ℝ (Newton.slope f k) x _ = fderiv ℝ (Newton.slope g k) x _
  rw [h1.fderiv_eq]

theorem laplacian_const (c : ℝ) : laplacian (fun _ => c) x = 0 := by
  have h (c : ℝ) (k : Fin 3) : Newton.slope (fun _ : Space => c) k = fun _ => 0 := by
    funext y
    simp [Newton.slope]
  simp [laplacian,divField,h]

theorem well_eq_zero (hε : 0 < ε) (h : ‖x‖ < ε ∨ 3 / 2 * ε < ‖x‖) : well ε x = 0 := by
  rw [well]
  rcases h with h | h
  · have h1 : cap ε =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
      exact cap_one hε (le_of_lt hy)
    rw [laplacian_congr h1,laplacian_const,mul_zero]
  · have h1 : cap ε =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with y hy
      exact cap_zero hε (le_of_lt hy)
    rw [laplacian_congr h1,laplacian_const,mul_zero]

theorem continuous_well (ε : ℝ) : Continuous (well ε) :=
  continuous_const.mul (continuous_laplacian (contDiff_cap ε))

theorem compact_well (hε : 0 < ε) : HasCompactSupport (well ε) :=
  (compact_laplacian (compact_cap hε)).mul_left

theorem well_region (hε : 0 < ε) (p : Space) :
    tsupport (fun x => well ε (x - p)) ⊆ {x | ε ≤ ‖x - p‖ ∧ ‖x - p‖ ≤ 3 / 2 * ε} := by
  have hc : Continuous fun x : Space => ‖x - p‖ := (continuous_id.sub continuous_const).norm
  refine closure_minimal (fun x hx => ?_) ((isClosed_le continuous_const hc).inter
    (isClosed_le hc continuous_const))
  by_contra h
  refine hx (well_eq_zero hε ?_)
  by_contra! h1
  exact h h1

theorem well_regular (hε : 0 < ε) {s : Bool} {L : ℕ} (hL : ‖p‖ + 2 * ε < L) :
    (Piece.well s L ε p).Regular := by
  refine ⟨(continuous_well ε).comp (continuous_id.sub continuous_const),
    (compact_well hε).comp_homeomorph (Homeomorph.subRight p),fun x hx => ?_⟩
  rw [mem_ball_zero_iff]
  have h1 := (well_region hε p hx).2
  have h2 := norm_le_norm_sub_add x p
  linarith

/-- The window annihilates harmonic functions and reads the pole. -/
theorem integral_well (hε : 0 < ε) (y : Space) :
    ∫ x, well ε x * ‖x - y‖⁻¹ = cap ε y := by
  have h := Tensor.integral_laplacian_inv (contDiff_cap ε) (compact_cap hε) y
  simp only [well,mul_assoc]
  rw [integral_const_mul,h]
  field_simp

/-- The scaling of the window. -/
theorem well_scale (ε : ℝ) (x : Space) : well ε x = ε⁻¹ ^ 2 * well 1 (ε⁻¹ • x) := by
  have h : cap ε = fun z => cap 1 (ε⁻¹ • z) := by
    funext z
    simp only [cap,norm_smul,norm_inv,Real.norm_eq_abs,mul_pow,inv_pow,sq_abs,one_pow,div_one]
    congr 2
    ring
  rw [well,h,Tensor.laplacian_rescale (contDiff_cap 1),well]
  ring

theorem exists_well_bound : ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∀ x, |well ε x| ≤ K / ε ^ 2 := by
  obtain ⟨K,hK⟩ := (compact_well one_pos).exists_bound_of_continuous (continuous_well 1)
  refine ⟨max K 1,by positivity,fun ε hε x => ?_⟩
  rw [well_scale,abs_mul,abs_of_pos (by positivity),div_eq_mul_inv,mul_comm _ ((ε ^ 2)⁻¹),
    inv_pow]
  gcongr
  exact (hK _).trans (le_max_left _ _)

/-- Points which are apart are at a distance. -/
theorem Apart.symm {r : ℝ} {q : Space} (h : Apart r p q) : Apart r q p :=
  ⟨h.1.symm,fun a => (h.2 a).imp Eq.symm fun h1 => by rwa [abs_sub_comm]⟩

theorem Apart.dist {r : ℝ} {q : Space} (h : Apart r p q) : 4 * r < ‖p - q‖ := by
  obtain ⟨a,ha⟩ : ∃ a : Fin 3, p a ≠ q a := by
    by_contra! h1
    exact h.1 (PiLp.ext h1)
  exact ((h.2 a).resolve_left ha).trans_le (Tensor.abs_apply_le (p - q) a)

/-- What a word contains at a point lies in a small ball. -/
theorem Kind.inside (hε : 0 < ε) (L : ℕ) (κ : Kind) :
    ∀ b ∈ κ.pieces L ε p, b.region ⊆ closedBall p (3 / 2 * ε) := by
  have h0 : ({p} : Set Space) ⊆ closedBall p (3 / 2 * ε) :=
    singleton_subset_iff.mpr (mem_closedBall_self (by positivity))
  have h1 (s : Bool) : (Piece.well s L ε p).region ⊆ closedBall p (3 / 2 * ε) := fun x hx => by
    rw [mem_closedBall,dist_eq_norm]
    exact (well_region hε p hx).2
  cases κ with
  | double t => simpa [Kind.pieces,Piece.region] using h0
  | single t => simpa [Kind.pieces,Piece.region] using h0
  | residue s t =>
    intro b hb
    simp only [Kind.pieces,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact h1 s
    · exact h0

theorem Kind.clear (hε : 0 < ε) {L : ℕ} (hL : ‖p‖ + 2 * ε < L) (κ : Kind) :
    Clear (κ.pieces L ε p) := by
  cases κ with
  | double t => exact ⟨by simp [Kind.pieces,Piece.Regular],by simp [Kind.pieces]⟩
  | single t => exact ⟨by simp [Kind.pieces,Piece.Regular],by simp [Kind.pieces]⟩
  | residue s t =>
    refine ⟨fun b hb => ?_,?_⟩
    · simp only [Kind.pieces,List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl | rfl
      · exact well_regular hε hL
      · trivial
    · simp only [Kind.pieces,List.pairwise_cons,List.mem_singleton,forall_eq,List.not_mem_nil,
        IsEmpty.forall_iff,implies_true,List.Pairwise.nil,and_true]
      refine disjoint_left.mpr fun x hx hp => ?_
      have h1 := (well_region hε p hx).1
      rw [show x = p from hp,sub_self,norm_zero] at h1
      linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
