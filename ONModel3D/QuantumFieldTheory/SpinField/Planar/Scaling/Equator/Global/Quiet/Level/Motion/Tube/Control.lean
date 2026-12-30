module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Tube.Parts
public import UniqueCFT.Analysis.Modular.Bisognano.Control
import Mathlib.Tactic.Positivity

/-! Control on the spectral cone gives uniform decay after cutting off
away from that cone. Each integration by parts stays on the original
compact set of position variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Tube

open Complex MeasureTheory Filter Set
open UniqueCFT.Modular.Bisognano (Flat partialAt Amplitude)
open scoped ContDiff Topology
open UniqueCFT.Modular.Bisognano (thickening)

variable {m : ℕ} {K S : Set (Flat m)} {D : Set ℂ} {P : Phase m} {g : ℂ → Flat m → ℂ}

structure Control (P : Phase m) (D : Set ℂ) (K S : Set (Flat m)) : Prop where
  compact : IsCompact D
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ D, ∀ p ∈ S, ∀ x ∈ K, ‖P.plane z p x‖ ≤ C

theorem control (hd : IsCompact D) (hk : IsCompact K) (hs : S.Nonempty)
    (h : ∀ z ∈ D, ∀ p ∈ S, ∀ x ∈ K, (P.angle z p x).re ≤ 0) :
    Control P D K (thickening S) := by
  have hcompact := hd.prod ((isCompact_closedBall (0 : Flat m) 2).prod hk)
  obtain ⟨C,hC⟩ := hcompact.exists_bound_of_continuousOn P.plane_smooth.continuous.continuousOn
  refine ⟨hd,|C|,abs_nonneg _,fun z hz p hp x hx => ?_⟩
  obtain ⟨q,hq,hpq⟩ := (Metric.infDist_lt_iff hs).mp
    ((show Metric.infDist p S ≤ 1 from hp).trans_lt (by norm_num : (1:ℝ)<2))
  have hw : p - q ∈ Metric.closedBall (0 : Flat m) 2 := by
    rw [Metric.mem_closedBall,dist_zero_right,← dist_eq_norm]
    exact hpq.le
  obtain ⟨L,hL⟩ := P.momentum z x
  have he : P.plane z p x = P.plane z (p - q) x * P.plane z q x := by
    simp only [Phase.plane,← exp_add,hL,map_sub,sub_add_cancel]
  have hu : ‖P.plane z q x‖ ≤ 1 := by
    rw [Phase.plane,norm_exp,Real.exp_le_one_iff]
    exact h z hz q hq x hx
  rw [he,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans
    ((hC (z,p-q,x) ⟨hz,hw,hx⟩).trans (le_abs_self _))

namespace Control

theorem uniform (h : Control P D K S) (hg : Weight K g) :
    ∃ C : ℝ, ∀ z ∈ D, ∀ p ∈ S, ‖P.transform K g z p‖ ≤ C := by
  obtain ⟨A,hA,ha⟩ := h.bound
  obtain ⟨B,hb⟩ := (h.compact.prod hg.compact).exists_bound_of_continuousOn
    hg.smooth.continuous.continuousOn
  have hi : IntegrableOn (fun _ => A * B) K :=
    continuous_const.continuousOn.integrableOn_compact hg.compact
  refine ⟨∫ _ in K, A * B,fun z hz p hp => norm_integral_le_of_norm_le hi ?_⟩
  filter_upwards [ae_restrict_mem hg.compact.measurableSet] with x hx
  rw [norm_mul]
  exact mul_le_mul (ha z hz p hp x hx) (hb (z,x) ⟨hz,hx⟩) (norm_nonneg _) hA

theorem rapid (h : Control P D K S) (hg : Weight K g) (k : ℕ) :
    ∃ C : ℝ, ∀ z ∈ D, ∀ p ∈ S, ‖p‖ ^ k * ‖P.transform K g z p‖ ≤ C := by
  induction k generalizing g with
  | zero =>
    obtain ⟨C,hC⟩ := h.uniform hg
    exact ⟨C,fun z hz p hp => by simpa using hC z hz p hp⟩
  | succ k ih =>
    choose q hq he using P.coordinate hg
    choose C hC using fun i => ih (hq i)
    refine ⟨∑ i, |C i|,fun z hz p hp => ?_⟩
    have hu : ‖(‖p‖^k * ‖P.transform K g z p‖ : ℝ) • p‖ ≤ ∑ i, |C i| := by
      apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ∑ i, |C i|)).mpr
      intro i
      rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity)]
      have hv := hC i z hz p hp
      rw [← he i,norm_mul,Complex.norm_real,mul_comm ‖p i‖,← mul_assoc] at hv
      exact hv.trans ((le_abs_self _).trans (Finset.single_le_sum
        (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
    rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_right_comm] at hu
    rwa [pow_succ]

end Control
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Tube
