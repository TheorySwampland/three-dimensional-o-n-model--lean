module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Cap
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith

/-! A normalized latitude test inside the prescribed angular patch.
All three cap radii lie in one fixed compact interior interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop

open Filter Set
open scoped Topology

open MeasureTheory Real
open scoped ContDiff

/-- Coordinates are polar angle followed by cap radius. -/
def patch : Set (ℝ × ℝ) :=
  Ioo (π / 2 - 1 / 50) (π / 2 + 1 / 50) ×ˢ Ioo (49 / 100) (52 / 100)

theorem exists_weight :
    ∃ η : ℝ × ℝ → ℝ, Weight η ∧ ContDiff ℝ ∞ η ∧ 0 ≤ η ∧ tsupport η ⊆ patch := by
  have hc : (π / 2, (1 / 2 : ℝ)) ∈ patch := by
    change π / 2 ∈ Ioo _ _ ∧ (1 / 2 : ℝ) ∈ Ioo _ _
    exact ⟨⟨by linarith, by linarith⟩, by norm_num⟩
  have ho : IsOpen patch := isOpen_Ioo.prod isOpen_Ioo
  obtain ⟨f, hf, hk, hd, hr, hv⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (ho.mem_nhds hc)
  have hn : 0 ≤ f := fun z => (hr (mem_range_self z)).1
  have hi : 0 < ∫ z, f z :=
    hd.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hk hn
      (hv.trans_ne one_ne_zero)
  let c := (∫ z, f z)⁻¹
  have hs : ContDiff ℝ ∞ (fun z => c * f z) := contDiff_const.mul hd
  refine ⟨_, ⟨hs.of_le (by simp), hk.mul_left, ?_⟩, hs,
    (fun z => mul_nonneg (inv_pos.mpr hi).le (hn z)), tsupport_mul_subset_right.trans hf⟩
  rw [integral_const_mul]
  exact inv_mul_cancel₀ hi.ne'

variable {z : ℝ × ℝ}

theorem ratio_mem (hz : z ∈ patch) : sin z.1 / sin z.2 ∈ Ioo (3 / 2 : ℝ) 3 := by
  obtain ⟨⟨ht, ht'⟩, ⟨hr, hr'⟩⟩ := hz
  have hp : 0 < z.2 := by linarith only [hr]
  have hl : 1 / 3 < sin z.2 := by
    have h₃ := pow_le_pow_left₀ hp.le hr'.le 3
    linarith only [h₃, hr, sin_gt_sub_cube hp]
  have hv := (abs_le.mp (abs_sin_sub_sin_le z.1 (π / 2))).1
  rw [sin_pi_div_two] at hv
  have hθ : |z.1 - π / 2| < 1 / 50 := abs_lt.mpr ⟨by linarith only [ht], by linarith only [ht']⟩
  have hr₀ : 0 < sin z.2 := by linarith only [hl]
  refine ⟨(lt_div_iff₀ hr₀).mpr ?_, (div_lt_iff₀ hr₀).mpr ?_⟩
  · linarith only [hv, hθ, sin_le hp.le, hr']
  · linarith only [sin_le_one z.1, hl]

theorem cap_mem (hz : z ∈ patch) :
    ({z.1 - z.2, z.1 + z.2, z.2} : Set ℝ) ⊆ Icc (2 / 5) (11 / 5) := by
  obtain ⟨⟨ht, ht'⟩, ⟨hr, hr'⟩⟩ := hz
  intro r hradius
  simp only [mem_insert_iff, mem_singleton_iff] at hradius
  rcases hradius with rfl | rfl | rfl <;> constructor <;>
    linarith only [ht, ht', hr, hr', pi_gt_three, pi_lt_d2]

variable {η : ℝ × ℝ → ℝ}

theorem Weight.integrable_latitude (h : Weight η) (hp : tsupport η ⊆ patch)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Icc (2 / 5) (11 / 5))) :
    Integrable (latitude η u) := by
  have hm : ContinuousOn (fun z => u (z.1 - z.2)) (tsupport η) :=
    hu.comp (continuous_fst.sub continuous_snd).continuousOn
      fun _ hz => cap_mem (hp hz) (by simp)
  have ha : ContinuousOn (fun z => u (z.1 + z.2)) (tsupport η) :=
    hu.comp (continuous_fst.add continuous_snd).continuousOn
      fun _ hz => cap_mem (hp hz) (by simp)
  have hr : ContinuousOn (fun z => u z.2) (tsupport η) :=
    hu.comp continuous_snd.continuousOn fun _ hz => cap_mem (hp hz) (by simp)
  have hd : Continuous (fun z => fderiv ℝ η z (0, 1)) :=
    (h.smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hv : Continuous (fun z : ℝ × ℝ => 2 * sin z.1) :=
    continuous_const.mul (Real.continuous_sin.comp continuous_fst)
  have hc : ContinuousOn (latitude η u) (tsupport η) :=
    ((hm.add ha).mul h.smooth.continuous.continuousOn).add
      ((hv.continuousOn.mul hr).mul hd.continuousOn)
  exact (hc.integrableOn_compact h.compact).integrable_of_forall_notMem_eq_zero fun z hz => by
    simp [latitude, image_eq_zero_of_notMem_tsupport hz, fderiv_of_notMem_tsupport ℝ hz]

/-- A compact-interval strong-source expansion supplies the latitude
experiment. In particular, no derivative estimate on the remainder
of the expansion is needed. -/
theorem Weight.expansion (h : Weight η) (hp : tsupport η ⊆ patch)
    {u : ℝ → ℝ → ℝ} {a : ℝ} {c ε : ℝ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (hu : ∀ᶠ T in atTop, ContinuousOn (u T) (Icc (2 / 5) (11 / 5)) ∧
      ∀ r ∈ Icc (2 / 5 : ℝ) (11 / 5), |u T r - (a + c T * sin r)| ≤ ε T) :
    Expansion η u a := by
  refine ⟨c, ε, he, ?_⟩
  filter_upwards [hu] with T hT
  exact ⟨(abs_nonneg _).trans (hT.2 1 (by norm_num)), h.integrable_latitude hp hT.1,
    fun z hz r hr => hT.2 r (cap_mem (hp hz) hr)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop
end
