module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Trend
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine convergence of the two kernels with finite observations.
The causal solution is controlled in a window weighted from its center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep

open Filter Finset Real MeasureTheory Reference Contact
open Selection.Meet.Reading (Hilbert)
open Selection.Meet (PositiveScale depth)
open Recovery.Letter (Word)
open Feedback (summed)
open Recursion (Moving Rigid Visible Detects residual)
open Couple (solve total)
open scoped Classical

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype I]
    {σ : Type*} {F : Filter σ} {K : σ → ℕ} {q : σ → ℕ → Letters A}
    {H : ∀ s, History I (q s)} {M₀ : ℕ → (I → ℝ) →L[ℝ] I → ℝ}
    {h : ∀ s j S x, 0 < entries (q s j) S x} {hh : ∀ s j, Homogeneous (q s j)}
    {V : σ → ℕ → ∀ l, Word A l → ℝ} {k : ℕ} {d D P r c C γ κ : ℝ} {y B : σ → ℝ}


variable {p : Letters A} {L₀ : ℕ → (I → ℝ) →ₗ[ℝ] Hilbert p}

theorem stable [F.NeBot] {x : σ → ℝ} {R : ℕ}
    (hy : PositiveScale F y) (hK : K = depth y R)
    (u : Trends F K H M₀ L₀)
    (hr : r ∈ Set.Ioo (0:ℝ) 1) (hc : c ≤ -log r) (hγ : 0 < γ) (hγ' : γ < c)
    (hR : 8 ≤ γ/2*R) (hd : 0 < d) (hD : 0 < D) (hP : 0 < P) (hk : 1 ≤ k) (hκ : 0 < κ)
    (hq : ∀ s j, Lower (q s j) κ) (hp : Lower p κ)
    (h₀ : ∀ S z, 0 < entries p S z) (hh₀ : Homogeneous p)
    (e : ∀ᶠ s in F, (H s).Estimates (h s) k (3*K s+1) d D r (y s))
    (a : ∀ᶠ s in F, (H s).Related (hh s) (V s) k (3*K s+1) d P (B s))
    (J : Finset (Probe.Index A))
    (hv : Visible M₀ (fun l => panelAt J h₀ hh₀ (L₀ l)) (γ/2))
    (hM : Rigid M₀ γ) (hx : ∀ᶠ s in F, 0 ≤ x s)
    (hdet : Detects F K M₀ γ (estimate H K) (fun s => y s^((3:ℝ)/2)) x) :
    (∃ Z > (0:ℝ), Moving F K (matrix H K M₀) M₀ c Z) ∧
    (∀ j : ℤ, ∃ C > (0:ℝ), ∀ᶠ s in F,
      ‖residual K (matrix H K M₀) (estimate H K) s j‖ ≤ C*y s^((3:ℝ)/2)) ∧
    ∃ C > (0:ℝ), ∀ᶠ s in F, ∀ j : ℤ, j.natAbs ≤ K s →
      ‖estimate H K s j‖ ≤ C*(x s+y s^((3:ℝ)/2))*exp (γ*j.natAbs) := by
  have hg := half_pos hγ
  have hg' := half_lt_self hγ
  have h₁ := hg'.le.trans (hγ'.le.trans hc)
  have hy' (N : ℝ) : ∀ᶠ s in F,
      N*(y s)⁻¹ ≤ y s^((3:ℝ)/2)*exp (γ/2*((K s:ℝ)/2)) := by
    rw [hK]
    exact shield hy hg.le hR N
  have hρ := hy.pos.mono fun _ hs => Real.rpow_pos_of_pos hs ((3:ℝ)/2)
  have hm := margin_pos hD hr.2
  let O₀ := fun l => panelAt J h₀ hh₀ (L₀ l)
  obtain ⟨Z,hZ,hmv,ho⟩ := u.moving hr hc (hγ.trans hγ').le hd hD hk hκ hq hp h₀ hh₀ hh e J
  obtain ⟨A,hA,ha⟩ := observed J O₀ hκ hd hk hD hP hr h₁ hg.le hy hq e a
  refine ⟨⟨Z,hZ,hmv⟩,fun j => ?_,?_⟩
  · exact ⟨2*margin D r,by positivity,residuals_fixed hD hr h₁ hg.le hy u.growing
      (by simpa only [one_mul] using hy' 1) e M₀ j⟩
  refine Recursion.refined hmv ho hg hg' hγ' (hm.trans_le (le_max_left _ A)) hv hM hρ hx
    (y := fun _ => 1) (Y := fun s => (y s)⁻¹) ?_ ?_ ?_ hy' ?_ ?_ hdet
  · filter_upwards [hy.pos,hy.zero.eventually_le_const one_pos] with s hs hs'
    exact Real.rpow_le_one hs.le hs' (by norm_num)
  · exact hy.pos.mono fun _ hs => (inv_pos.mpr hs).le
  · intro N
    rw [show γ-γ/2 = γ/2 by ring]
    filter_upwards [hy.pos,hy.zero.eventually_le_const one_pos,hy' (max N 0)] with s hs hs' hu
    exact (mul_le_mul (le_max_left N 0) ((one_le_inv₀ hs).mpr hs') zero_le_one
      (le_max_right N 0)).trans hu
  · filter_upwards [residuals hD hr h₁ hy e M₀,hy.pos] with s hs hs' j hj
    exact (hs j hj).trans (mul_le_mul_of_nonneg_right (le_max_left _ A) (by positivity))
  · filter_upwards [ha,hy.pos] with s hs hs' j hj
    exact (hs j hj).trans (mul_le_mul_of_nonneg_right (le_max_right (margin D r) _) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep
