module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Local
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The conjugation of the unit disk keeps invariant operators local near a
point. The reflected operator lies in a thin annulus, since concentric disks are
exchanged. At a point of the circle away from the reflected point a disk whose
diameter joins the centre and the reflected point is separated from the point.
This controls the invariant operators there, and the thin annulus controls the
others, because every small disk on the circle meets the inner disk. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner

open Metric Set
open UniqueCFT.Geometry.Wedge (Motion Flow conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation anti)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Set ℂ → VonNeumannAlgebra H} {U : Subgroup (Motion H)}
    {J : Conjugation H} {l : Flow (Motion H)}

/-- At a point outside a disk around the centre, the conjugation maps invariant
operators into the commutant of every disk whose reflection lies in the disk. -/
@[expose] def Separates (N : Set ℂ → VonNeumannAlgebra H) (U : Subgroup (Motion H))
    (J : Conjugation H) : Prop :=
  ∀ (w y : ℂ) (r : ℝ), 0 ∈ ball w r → y ∉ closedBall w r → ∃ δ > 0, ∀ B ∈ N (ball y δ), Fixed U B →
    ∀ (x : ℂ) (ρ : ℝ), 0 < ρ → ρ < ‖x‖ → (∀ z ∈ ball x ρ, Corner.flip z ∈ ball w r) →
      J.push B ∈ (N (ball x ρ)).commutant

/-- The algebra of all operators that commute with an operator and its adjoint. -/
private noncomputable def around (X : H →L[ℂ] H) : VonNeumannAlgebra H where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ {X}
  centralizer_centralizer' := by simp

private theorem mem_around {X B : H →L[ℂ] H} (h₁ : X * B = B * X) (h₂ : star X * B = B * star X) :
    B ∈ around X := by
  change B ∈ StarSubalgebra.centralizer ℂ {X}
  rw [StarSubalgebra.mem_centralizer_iff]
  rintro _ rfl
  exact ⟨h₁,h₂⟩

private theorem around_commutant (X : H →L[ℂ] H) : X ∈ (around X).commutant := by
  refine VonNeumannAlgebra.mem_commutant_iff.mpr fun B hB => ?_
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp (show B ∈ StarSubalgebra.centralizer ℂ {X} from hB) X rfl).1.symm

private theorem le_around {X : H →L[ℂ] H} {M : VonNeumannAlgebra H} (h : X ∈ M.commutant) : M ≤ around X :=
  fun B hB => mem_around (VonNeumannAlgebra.mem_commutant_iff.mp h B hB).symm
    (VonNeumannAlgebra.mem_commutant_iff.mp (star_mem h) B hB).symm

private theorem parallelogram (x y : ℂ) :
    dist y ((1/2 : ℝ) • x) ^ 2 = ‖y‖ ^ 2 / 2 + dist y x ^ 2 / 2 - ‖x‖ ^ 2 / 4 := by
  rw [dist_eq_norm, dist_eq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem fixed_of_separates (h : Concentric N U J l) (hs : Separates N U J)
    (hfill : ∀ {A B : Set ℂ}, IsOpen A → IsOpen B → Bornology.IsBounded B → (A ∩ B).Nonempty →
      ∀ {L : VonNeumannAlgebra H}, N A ≤ L → (∀ X ∈ N B, Fixed U X → X ∈ L) → N B ≤ L)
    (hout : ∀ (w : ℂ) {r R : ℝ}, 0 < r → r < R → (N (closedBall w r)ᶜ).commutant ≤ N (ball w R))
    {x : ℂ} (hx : x ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ X ∈ N (ball x ρ), Fixed U X → J.push X ∈ N (ball (Corner.flip x) ε) := by
  let x' := Corner.flip x
  let m := ‖x'‖
  have hm : 0 < m := norm_pos_iff.mpr (flip_ne hx)
  let e := min ε m / 4
  have he : 0 < e := by positivity
  have he₁ : 4 * e ≤ ε := by
    have := min_le_left ε m
    change 4 * (min ε m / 4) ≤ ε
    linarith only [this]
  let w := (1/2 : ℝ) • x'
  let r := √(m ^ 2 / 4 + e ^ 2 / 4)
  have hr₂ : r ^ 2 = m ^ 2 / 4 + e ^ 2 / 4 := Real.sq_sqrt (by positivity)
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hr : m / 2 < r := by
    refine lt_of_pow_lt_pow_left₀ 2 hr₀ ?_
    rw [hr₂, div_pow]
    have : 0 < e ^ 2 := by positivity
    linarith only [this]
  have hw : ‖w‖ = m / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    ring
  have h₀ : (0 : ℂ) ∈ ball w r := by rwa [mem_ball, dist_zero_left, hw]
  let K : Set ℂ := sphere 0 m ∩ {y | e ≤ dist y x'}
  have hK : IsCompact K :=
    (isCompact_sphere 0 m).inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hKr (y : ℂ) (hy : y ∈ K) : y ∉ closedBall w r := by
    rw [mem_closedBall, not_le]
    refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
    have h₁ : ‖y‖ = m := mem_sphere_zero_iff_norm.mp hy.1
    have h₂ : e ^ 2 ≤ dist y x' ^ 2 := pow_le_pow_left₀ he.le hy.2 2
    have h₃ : 0 < e ^ 2 := by positivity
    rw [hr₂, parallelogram, h₁]
    change m ^ 2 / 4 + e ^ 2 / 4 < m ^ 2 / 2 + dist y x' ^ 2 / 2 - m ^ 2 / 4
    linarith only [h₂,h₃]
  choose! d hd hdl using fun y (hy : y ∈ K) => hs w y r h₀ (hKr y hy)
  obtain ⟨δ,hδ,hδs⟩ := lebesgue_number_lemma_of_metric (s := K) (c := fun y : K => ball y.val (d y)) hK
    (fun _ => isOpen_ball) fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (hd y hy)⟩
  let η := min (min (δ/4) (r - m/2)) (min e (m/4))
  have hη : 0 < η := lt_min (lt_min (by positivity) (sub_pos.mpr hr)) (lt_min he (by positivity))
  have hη₁ : η ≤ δ/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hη₂ : η ≤ r - m/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη₃ : η ≤ e := (min_le_right _ _).trans (min_le_left _ _)
  have hη₄ : η ≤ m/4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ρ,hρ,hsub⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < ‖x‖ ∧ ∀ z ∈ ball x ρ, dist (Corner.flip z) x' < η := by
    obtain ⟨q,hq,hq'⟩ := Metric.continuousAt_iff.mp (continuousAt_flip hx) η hη
    refine ⟨min q (‖x‖/2),lt_min hq (by positivity),?_,fun z hz => hq' ?_⟩
    · exact (min_le_right _ _).trans_lt (half_lt_self (norm_pos_iff.mpr hx))
    · exact (mem_ball.mp hz).trans_le (min_le_left _ _)
  obtain ⟨hρx,hflip⟩ := hsub
  have hz₀ {z : ℂ} (hz : z ∈ ball x ρ) : z ≠ 0 := by
    rintro rfl
    rw [mem_ball, dist_zero_left] at hz
    exact hz.not_gt hρx
  have hlow {z : ℂ} (hz : z ∈ ball x ρ) : m - η < ‖z‖⁻¹ := by
    rw [← flip_norm]
    have h₁ := norm_sub_norm_le x' (Corner.flip z)
    have h₂ := hflip z hz
    rw [dist_comm, dist_eq_norm] at h₂
    linarith only [h₁,h₂]
  have hhigh {z : ℂ} (hz : z ∈ ball x ρ) : ‖z‖⁻¹ < m + η := by
    rw [← flip_norm]
    have h₁ := norm_sub_norm_le (Corner.flip z) x'
    have h₂ := hflip z hz
    rw [dist_eq_norm] at h₂
    linarith only [h₁,h₂]
  have hp₁ : 0 < m - η := by linarith only [hη₄,hm]
  have hp₂ : 0 < m + η := by linarith only [hη,hm]
  refine ⟨ρ,hρ,fun X hX hu => ?_⟩
  let X' := J.push X
  have start : N (ball 0 (m - η)) ≤ around X' := by
    refine le_around ?_
    have h₁ : X ∈ N (ball 0 (Real.exp (-Real.log (m - η)))) := by
      refine h.generated.mono (fun z hz => ?_) hX
      rw [Real.exp_neg, Real.exp_log hp₁, mem_ball_zero_iff]
      exact (lt_inv_comm₀ hp₁ (norm_pos_iff.mpr (hz₀ hz))).mp (hlow hz)
    have h₂ := J.push_mem_image h₁
    rwa [h.centred, neg_neg, Real.exp_log hp₁] at h₂
  have far : N (closedBall 0 (m + η))ᶜ ≤ around X' := by
    refine le_around ?_
    have h₁ : X ∈ (N (ball 0 (Real.exp (-Real.log (m + η))))).commutant := by
      refine h.apart isOpen_ball isOpen_ball (disjoint_left.mpr fun z hz hz' => ?_) hX
      rw [Real.exp_neg, Real.exp_log hp₂, mem_ball_zero_iff] at hz
      exact hz.not_gt ((inv_lt_comm₀ (norm_pos_iff.mpr (hz₀ hz')) hp₂).mp (hhigh hz'))
    rw [← h.centred, Real.exp_log hp₂] at h₁
    exact h.apart isClosed_closedBall.isOpen_compl isOpen_ball
      (disjoint_compl_left_iff_subset.mpr ball_subset_closedBall) (J.mem_image.mp h₁)
  have mid (y : ℂ) (hy : y ∈ K) : N (ball y δ) ≤ around X' := by
    have hn : ‖y‖ = m := mem_sphere_zero_iff_norm.mp hy.1
    refine hfill isOpen_ball isOpen_ball isBounded_ball ⟨(1 - 2*η/m : ℝ) • y,?_,?_⟩ start fun B hB hBu => ?_
    · have h₁ : 0 ≤ 1 - 2*η/m := by
        rw [sub_nonneg, div_le_one hm]
        linarith only [hη₄,hm]
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg h₁, hn, sub_mul, one_mul,
        div_mul_cancel₀ _ hm.ne']
      linarith only [hη]
    · rw [mem_ball, dist_eq_norm, show (1 - 2*η/m : ℝ) • y - y = (-(2*η/m) : ℝ) • y by
        rw [sub_smul, one_smul, neg_smul]; abel, norm_smul, hn, norm_neg,
        Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hm.ne']
      linarith only [hη₁,hδ]
    obtain ⟨⟨y',hy'⟩,hsub⟩ := hδs y hy
    have h₁ := hdl y' hy' B (h.generated.mono hsub hB) hBu x ρ hρ hρx fun z hz => by
      have h₂ := hflip z hz
      have h₃ : dist x' w = m/2 := by
        rw [dist_eq_norm, show x' - w = (1/2 : ℝ) • x' by
          change x' - (1/2 : ℝ) • x' = (1/2 : ℝ) • x'
          module, norm_smul, Real.norm_of_nonneg (by norm_num)]
        change 1/2 * m = m/2
        ring
      rw [mem_ball]
      have h₄ := dist_triangle (Corner.flip z) x' w
      linarith only [h₂,h₃,h₄,hη₂]
    have h₂ (Z : H →L[ℂ] H) (hZ : Z ∈ N (ball x ρ)) : J.push Z * B = B * J.push Z := by
      have h₃ := J.push_commute (VonNeumannAlgebra.mem_commutant_iff.mp h₁ Z hZ)
      rwa [J.push_twice] at h₃
    refine mem_around (h₂ X hX) ?_
    have h₃ := h₂ (star X) (star_mem hX)
    rwa [J.push_star] at h₃
  have cover : N (closedBall x' (ε/2))ᶜ ≤ around X' := by
    refine h.generated.generate _ _ isClosed_closedBall.isOpen_compl fun z hz => ?_
    have hz' : ε/2 < dist z x' := lt_of_not_ge fun hh => hz (mem_closedBall.mpr hh)
    rcases lt_or_ge ‖z‖ (m - η) with h₁ | h₁
    · exact ⟨_,isOpen_ball,mem_ball_zero_iff.mpr h₁,start⟩
    rcases lt_or_ge (m + η) ‖z‖ with h₂ | h₂
    · exact ⟨_,isClosed_closedBall.isOpen_compl,fun hh => h₂.not_ge (mem_closedBall_zero_iff.mp hh),far⟩
    have hz₁ : 0 < ‖z‖ := hp₁.trans_le h₁
    let y := (m / ‖z‖) • z
    have hn : ‖y‖ = m := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hz₁.ne']
    have hzy : dist z y ≤ η := by
      rw [dist_eq_norm, show z - y = ((‖z‖ - m) / ‖z‖) • z by
        change z - (m / ‖z‖) • z = _
        rw [sub_div, div_self hz₁.ne', sub_smul, one_smul], norm_smul, Real.norm_eq_abs, abs_div,
        abs_of_pos hz₁, div_mul_cancel₀ _ hz₁.ne', abs_le]
      constructor <;> linarith only [h₁,h₂]
    refine ⟨_,isOpen_ball,mem_ball.mpr (hzy.trans_lt ?_),mid y ⟨mem_sphere_zero_iff_norm.mpr hn,?_⟩⟩
    · linarith only [hη₁,hδ]
    · have h₃ := dist_triangle z y x'
      change e ≤ dist y x'
      linarith only [h₃,hz',hzy,hη₃,he₁,he]
  exact hout x' (half_pos hε) (half_lt_self hε) (anti cover (around_commutant X'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner
