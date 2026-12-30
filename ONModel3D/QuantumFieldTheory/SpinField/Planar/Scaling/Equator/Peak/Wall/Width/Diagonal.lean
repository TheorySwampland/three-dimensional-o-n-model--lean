module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Radial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Square
import Mathlib.Topology.Bases
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Positivity

/-! Extract one subsequence for all integer logarithmic radii.
Between consecutive integers the actual mirror decreases and the
radial norm loses at most a fixed factor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width

open Filter Stress.Fixed StatisticalMechanics MeasureTheory Real
open NonGaussian (betaChi)
open Construction.Displacement (inBox_bounded mirror_antitone)
open scoped Topology

theorem Normalized.mirror_order {f : ℝ → ℝ} {T : Template f} {t a : ℕ → ℝ}
    {μ : ProbabilityMeasure (SpinConfiguration 2)} (h : Normalized T t a)
    (hμ : IsFreeBoundaryState betaChi μ) {v w : ℝ} (hvw : v ≤ w) :
    ∀ᶠ i in atTop, Shell.mirror μ (T.X (t i)) (terminal (t i+w)) / a i ≤
      Shell.mirror μ (T.X (t i)) (terminal (t i+v)) / a i := by
  filter_upwards [h.top.eventually T.bounded,h.top.eventually (T.localize _ (exp_pos v))]
    with i hb hs
  have hr : initial (exp v) (t i) ≤ terminal (t i+v) := by
    apply Nat.floor_mono
    rw [exp_add,mul_comm (exp (t i))]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (exp_pos _).le) (exp_pos _).le
  have hn : terminal (t i+v) ≤ terminal (t i+w) :=
    Nat.floor_mono (exp_le_exp.mpr (by gcongr))
  exact div_le_div_of_nonneg_right (mirror_antitone hμ (inBox_bounded μ hb hs) hr hn)
    (h.positive i).le

/-- The integer comparisons alone suffice for the radial midpoint test. -/
theorem select_radial {u : Ultrafilter ℕ} {M : ℕ → ℝ → ℝ} {m g : ℝ → ℝ} {D : ℝ}
    (hu : (u : Filter ℕ) ≤ atTop) (hD : 0 < D)
    (hlim : ∀ z : ℤ, Tendsto (fun i => M i z) u (𝓝 (m z)))
    (ho : ∀ v : ℝ, ∀ᶠ i in atTop, M i ⌈v⌉ ≤ M i v)
    (hn : ∀ v, 0 ≤ g v) (hp : 0 < m 0) (h₀ : m 0 ≤ g 0)
    (hc : ∀ v w : ℝ, g v ^ 2 ≤ g (v+w) * g (v-w))
    (hd : ∀ v : ℝ, g v ≤ D * m ⌈v⌉) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ RadialNorm (fun i v => M (k i) v) (1+D) 0 g := by
  have ht : Tendsto (fun i (z : ℤ) => M i z) u (𝓝 (fun z : ℤ => m z)) :=
    tendsto_pi_nhds.mpr hlim
  obtain ⟨k,hk,hl⟩ := (ht.mapClusterPt.mono hu).tendsto_subseq
  have hl' (z : ℤ) : Tendsto (fun i => M (k i) z) atTop (𝓝 (m z)) :=
    tendsto_pi_nhds.mp hl z
  have hg := hp.trans_le h₀
  refine ⟨k,hk,hn,by rwa [neg_zero],hc,?_,?_⟩
  · rw [neg_zero]
    have hm : Tendsto (fun i => M (k i) 0) atTop (𝓝 (m 0)) := by
      simpa only [Int.cast_zero] using hl' 0
    exact hm.eventually_le_const (h₀.trans_lt (lt_mul_of_one_lt_left hg
      (lt_add_of_pos_right _ hD)))
  · intro v hv
    rw [add_zero] at hv ⊢
    have hm := pos_of_mul_pos_right (hv.trans_le (hd v)) hD.le
    have hlt := (hd v).trans_lt (mul_lt_mul_of_pos_right (lt_add_of_pos_left D one_pos) hm)
    filter_upwards [((hl' ⌈v⌉).const_mul (1+D)).eventually_const_le hlt,
      hk.tendsto_atTop.eventually (ho v)] with i hi hi'
    exact hi.trans (mul_le_mul_of_nonneg_left hi' (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width
