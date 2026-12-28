module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Shape.Homogeneous
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Full

/-! A common shape of the visible separated tables selects the
whole field law. The visible condition may be imposed only on the
two clusters being compared. Neither existence of a visible cluster
nor a lower bound on its amplitude needs to be assumed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Shape

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation
open Selection.Observation (variance)
open Selection.Separate (read)
open Visible (all_of_doubling subvolume normalized_mesh variance_eq)

variable {ν : State} {S : LatticeFamily} {p : RealTest} {P Q : FieldLaw 2}
    (h : Shape ν S p) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0)

include hν hS hp

theorem exists_visible : ∃ P ∈ clusterLaws ν S p, 0 < line P 1 := by
  by_contra! hzero
  obtain ⟨P, hP⟩ := cluster_nonempty hν hS hp
  exact (hzero P hP).not_gt (all_of_doubling hν hS hp (d := 1) (by norm_num)
    (fun Q hQ hq => ((hzero Q hQ).not_gt hq).elim) hP)

private theorem variance_unit (hQ : Q ∈ clusterLaws ν S p) (hu : 0 < line Q 1) :
    variance (normalizedLaw Q) p = (line Q 1)⁻¹ := by
  simp only [variance, FirstZero.Ball.RealWord, mixedMoment, Fin.prod_const]
  erw [normalizedLaw, second_map_smul, (cluster_unit hν hS hp hQ).2,
    mul_one, inv_pow, Real.sq_sqrt hu.le]

include h

theorem scales :
    ∃ d : ℝ, d < 3/2 ∧ ∀ P ∈ clusterLaws ν S p, 0 < line P 1 ∧ Scales P d := by
  obtain ⟨P, hP, hu⟩ := exists_visible hν hS hp
  obtain ⟨d, hd⟩ := h.profile hν hS hp hP hu
  have ht := subvolume hν hS hp hP hu (h.homogeneous hν hS hp hP hu hd)
  have hk : 1/8 < (2:ℝ) ^ (-2*d) := by
    rw [show (1:ℝ)/8 = 2 ^ (-(3:ℝ)) by rw [Real.rpow_neg zero_le_two]; norm_num]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith only [ht])
  obtain ⟨c, hc, hc'⟩ := exists_between hk
  have hv (R) (hR : R ∈ clusterLaws ν S p) : 0 < line R 1 := by
    refine all_of_doubling hν hS hp hc ?_ hR
    intro Q hQ hq
    apply (lt_div_iff₀ hq).mp
    rw [← h.ratio hP hu hQ hq _ two_pos, hd 2 two_pos]
    exact hc'
  refine ⟨d, ht, fun Q hQ => ⟨hv Q hQ, ?_⟩⟩
  apply Thermal.Crossing.Homogeneous.scales _ hν hS hp hQ ht hv
  exact h.homogeneous hν hS hp hQ (hv Q hQ) fun x hx =>
    (h.ratio hQ (hv Q hQ) hP hu x hx).trans (hd x hx)

theorem unique : (clusterLaws ν S p).Subsingleton := by
  intro P hP Q hQ
  obtain ⟨d, hd, hs⟩ := h.scales hν hS hp
  obtain ⟨hu, ha⟩ := hs P hP
  obtain ⟨hv, hb⟩ := hs Q hQ
  obtain ⟨_, _, hr, hk⟩ := normalized_reconstruction hν hS hp hP hu
  obtain ⟨_, _, ht, hl⟩ := normalized_reconstruction hν hS hp hQ hv
  have he (i) : read i (normalizedLaw P) = read i (normalizedLaw Q) :=
    Sparse.read_eq hr hk ht hl (h P hP hu Q hQ hv i.n) i.l i.compact i.separate
  have hw := variance_eq hr.1 ht.1 (normalized_mesh hν hS hp hP hu hr.1)
    (normalized_mesh hν hS hp hQ hv ht.1) he hp (normalized_scales ha hu)
      (normalized_scales hb hv) hd
  rw [variance_unit hν hS hp hP hu, variance_unit hν hS hp hQ hv] at hw
  apply Magnetic.eq_of_kernel hν hS hp hP hQ
  intro n l x hx
  have he' := h P hP hu Q hQ hv n l x hx
  erw [normalizedKernel, normalizedKernel, inv_injective hw] at he'
  exact mul_left_cancel₀ (pow_ne_zero n (inv_pos.mpr (Real.sqrt_pos.mpr hv)).ne') he'

theorem field (hQ : Q ∈ clusterLaws ν S p) :
    HasFieldLimit atBot (law ν S (axialUnit hν)) (normalizedLaw Q) := by
  obtain ⟨_, _, hs⟩ := h.scales hν hS hp
  have hl := full_of_subsingleton hν hS hp (h.unique hν hS hp) hQ
  have hx (a : ℕ → Spacing) (ha : Tendsto a atTop atBot) :
      HasFieldLimit atTop (fun i => law ν S (axialUnit hν) (a i)) (normalizedLaw Q) :=
    axialUnit_limit hν hS hp (tendsto_spacing_zero.comp ha) (hl.1.comp ha) (hs Q hQ).1
  obtain ⟨a, ha⟩ := (atBot : Filter Spacing).exists_seq_tendsto
  refine ⟨tendsto_of_seq_tendsto fun b hb => (hx b hb).1, fun n f =>
    ⟨((hx a ha).2 n f).1, fun c => integrable_law ν hS _ c n f, ?_⟩⟩
  exact tendsto_of_seq_tendsto fun b hb => ((hx b hb).2 n f).2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Shape
