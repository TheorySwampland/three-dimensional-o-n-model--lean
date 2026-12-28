module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Visible.Retain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Visible.Equal
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Deficit.Axis

/-! Positive axis readings on one doubling step propagate to all
large lattice scales, provided the common loss is strictly smaller
than the volume factor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Visible

open Critical Collision Filter NonGaussian Threshold
open Thermal.Crossing (axis_lower)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {d : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

include hν hS hp

theorem density (hd : 1/8 < d)
    (hs : ∀ P ∈ clusterLaws ν S p, 0 < line P 1 → d * line P 1 < line P 2) :
    ∃ c > (0 : ℝ), ∀ᶠ n in atTop, c * boxDensity ν n ≤ axial ν n := by
  apply retain hν hd
  intro c hc
  by_contra h
  choose v hv hh using fun i : ℕ => (not_eventually.mp h).forall_exists_of_atTop (i+1)
  have hpos (i) : 0 < v i := (Nat.succ_pos i).trans_le (hv i)
  have ht : Tendsto v atTop atTop :=
    tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (hv i)) tendsto_id
  have ha : Vanishing (fun i => reciprocal (v i) (hpos i)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)
  obtain ⟨k, P, hk, hl, _⟩ := probe_extract hν hS hp ha
  let u := v ∘ k
  have hu (i) : 0 < u i := hpos _
  have ht' : Tendsto u atTop atTop := ht.comp hk.tendsto_atTop
  have hp' := axis_lower hν hS hp hu ht' hl.1 hc
    (Eventually.of_forall fun i => (not_imp.mp (hh (k i))).1)
  have hP : P ∈ clusterLaws ν S p := ⟨_, ha.subseq hk, hl.1⟩
  have h₁ := tendsto_axial hν hS hp hu ht' hl.1 (m := u) one_pos
    (tendsto_const_nhds.congr fun i => (div_self (Nat.cast_pos.mpr (hu i)).ne').symm)
  have h₂ := tendsto_axial hν hS hp hu ht' hl.1 (m := fun i => 2*u i) two_pos
    (tendsto_const_nhds.congr fun i => by
      rw [Nat.cast_mul, Nat.cast_two, mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (hu i)).ne'])
  obtain ⟨i, hi⟩ := (Tendsto.eventually_lt (h₁.const_mul d) h₂
    (by rw [mul_left_comm]; exact mul_lt_mul_of_pos_left (hs P hP hp') two_pos)).exists
  rw [mul_left_comm d] at hi
  have hf : 0 < factor ν S p (u i) (hu i) := sq_pos_of_pos (probeUnit ν S p _).property
  exact (not_imp.mp (hh (k i))).2 (le_of_mul_le_mul_left hi.le hf)

theorem all_of_doubling (hd : 1/8 < d)
    (hs : ∀ P ∈ clusterLaws ν S p, 0 < line P 1 → d * line P 1 < line P 2)
    (hQ : Q ∈ clusterLaws ν S p) : 0 < line Q 1 := by
  obtain ⟨c, hc, hb⟩ := density hν hS hp hd hs
  obtain ⟨v, hv, ht, hl⟩ := Law.reciprocal_cluster hν hS hp hQ
  exact axis_lower hν hS hp hv ht hl hc (ht.eventually hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Visible
