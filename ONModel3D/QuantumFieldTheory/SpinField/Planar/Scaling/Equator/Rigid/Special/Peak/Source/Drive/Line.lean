module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Drive.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Path
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scale the true signed direction into a single affordable
segment. The amplitude and both endpoints are now controlled
by a common multiple of the spherical density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Drive

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point Config)
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_one cut_zero)
open Equator.Quiet.Profile (codim gain)
open Critical NonGaussian
open Source.Insertion (driveTest drive continuous_codim)
open Expansion (affine Along)
open scoped Topology

variable {u : Ultrafilter ℕ} {B H W C κ : ℝ} {G : Frame} {L D f : Point 2 → ℝ}

theorem test_price (hκ : 0 < κ) (hc : 2*κ*(C*H) ≤ 1)
    (hC : ∀ t, |codim G.ν t| ≤ C) (hH : ∀ y, |D y| ≤ H) (hf : 0 ≤ f)
    {t : ℝ} (ht : |t| ≤ 1) (y : Point 2) :
    affine f ((2*κ) • driveTest G f L D) t y ∈ Icc 0 (2*f y) := by
  have he : |t * (2*κ) * (-codim G.ν (G.t+L y) * D y)| ≤ 1 := by
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 2*κ),abs_mul,abs_neg]
    refine (mul_le_mul (mul_le_of_le_one_left (by positivity) ht) ?_
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)).trans hc
    exact mul_le_mul (hC _) (hH _) (abs_nonneg _) ((abs_nonneg _).trans (hC 0))
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  simp only [affine,driveTest,drive,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,mem_Icc]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right h₁ (hf y),
    mul_le_mul_of_nonneg_right h₂ (hf y)]

theorem applied {g : Point 2 → ℝ} (hB : 0 < B) (hW : 0 < W) (hg : Continuous g)
    (he : ∀ y, g y ∈ Icc 0 (2 * G.source (cut W) L y))
    (hf : ∀ y, G.source (cut W) L y ≤ B*Decay.density y) :
    Decay.Applied (2*B) g := by
  have hh (y) : |g y| ≤ 2*B*Decay.density y := by
    rw [abs_of_nonneg (he y).1,mul_assoc]
    exact (he y).2.trans (mul_le_mul_of_nonneg_left (hf _) (by norm_num))
  have hp : (1:ℝ) ∈ Ioc 0 1 := ⟨one_pos,le_rfl⟩
  have hv : Pairwise fun i j => 1 ≤ dist ((Fin.elim0 : Config 2 0) i) (Fin.elim0 j) :=
    fun i => Fin.elim0 i
  refine ⟨⟨⟨hp,by positivity,hv,fun i => Fin.elim0 i,hg.measurable,hh⟩,
    4*W,hp,by positivity,hv,fun i => Fin.elim0 i,?_,hg.measurable,fun y =>
      (hh y).trans (mul_le_of_le_one_right (by positivity) (Decay.unit _))⟩,fun y => (he y).1⟩
  intro y hy
  rw [Metric.mem_closedBall,dist_zero_right]
  refine le_of_not_gt fun ht => hy ?_
  have ha := (he y).2
  rw [Frame.source,cut_zero hW ht.le,zero_mul,mul_zero] at ha
  exact le_antisymm ha (he y).1

theorem segment (hν : IsFreeBoundaryState betaChi G.ν)
    (hB : 0 < B) (hW : 0 < W) (hl : Continuous L) (hd : Continuous D)
    (hf : ∀ y, G.source (cut W) L y ≤ B*Decay.density y)
    (hκ : 0 < κ) (hc : 2*κ*(C*H) ≤ 1)
    (hC : ∀ t, |codim G.ν t| ≤ C) (hH : ∀ y, |D y| ≤ H) :
    let f := G.source (cut W) L
    ∀ t : ℝ, |t| ≤ 1 → Decay.Applied (2*B) (affine f ((2*κ) • driveTest G f L D) t) := by
  intro f t ht
  have hh : Continuous (fun s => gain G.ν G.t (exp s)) :=
    continuous_iff_continuousAt.mpr fun _ => (Insertion.gain_hasDerivAt_exp hν _ _).continuousAt
  have hp : 0 ≤ f := fun y => mul_nonneg (cut_mem _ _).1
    (Equator.Quiet.Profile.gain_pos (exp_pos _)).le
  have hv : Continuous f :=
    (Equator.Quiet.Profile.Insertion.cut_smooth _).continuous.mul (hh.comp hl)
  have hg : Continuous (driveTest G f L D) :=
    (((continuous_codim hν).comp (continuous_const.add hl)).neg.mul hv).mul hd
  exact applied hB hW (hv.add ((hg.const_smul (2*κ)).const_smul t))
    (test_price hκ hc hC hH hp ht) hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Drive
end
