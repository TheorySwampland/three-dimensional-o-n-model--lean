module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Deficit.Retain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Deficit.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Reciprocal

/-! Testing a doubling only where the limiting axial value is
positive yields a lower bound on the entire late lattice tail. In
particular the initially excluded contact branch cannot occur. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open Critical Filter NonGaussian Threshold
open Equator.Rigid (line factor calibration tendsto_axial)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {n : ℕ → ℕ}

private theorem axis_lower (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hn : ∀ i, 0 < n i) (ht : Tendsto n atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (n i) (hn i))) atTop (𝓝 Q))
    {c : ℝ} (hc : 0 < c) (hb : ∀ᶠ i in atTop, c * boxDensity ν (n i) ≤ axial ν (n i)) :
    0 < line Q 1 := by
  obtain ⟨L,_,hL,_,hy⟩ := calibration hν hS hf
  have hu := tendsto_axial hν hS hf hn ht hl (m := n) one_pos
    (tendsto_const_nhds.congr fun i => (div_self (Nat.cast_pos.mpr (hn i)).ne').symm)
  have he : c * L ≤ 2 * line Q 1 := by
    apply ge_of_tendsto hu
    filter_upwards [hy n hn ht,hb] with i hi hb'
    refine (mul_le_mul_of_nonneg_left hi.1 hc.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hb' (sq_nonneg _)
  exact pos_of_mul_pos_right ((mul_pos hc hL).trans_le he) zero_le_two

theorem density_of_visible (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hd : ∀ Q ∈ clusterLaws ν S f, 0 < line Q 1 → line Q 1 < 4 * line Q 2) :
    ∃ c > (0 : ℝ), ∀ᶠ n in atTop, c * boxDensity ν n ≤ axial ν n := by
  apply density_of_step hν
  intro c hc
  by_contra h
  choose v hv hh using fun i : ℕ => (not_eventually.mp h).forall_exists_of_atTop (i+1)
  have hpos (i) : 0 < v i := (Nat.succ_pos i).trans_le (hv i)
  have ht : Tendsto v atTop atTop := tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (hv i)) tendsto_id
  have ha : Vanishing (fun i => reciprocal (v i) (hpos i)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)
  obtain ⟨k,Q,hk,hl,_⟩ := probe_extract hν hS hf ha
  let u := v ∘ k
  have hu (i) : 0 < u i := hpos _
  have ht' : Tendsto u atTop atTop := ht.comp hk.tendsto_atTop
  have hp := axis_lower hν hS hf hu ht' hl.1 hc
    (Eventually.of_forall fun i => (not_imp.mp (hh (k i))).1)
  have hQ : Q ∈ clusterLaws ν S f := ⟨_,ha.subseq hk,hl.1⟩
  have h₁ := tendsto_axial hν hS hf hu ht' hl.1 (m := u) one_pos
    (tendsto_const_nhds.congr fun i => (div_self (Nat.cast_pos.mpr (hu i)).ne').symm)
  have h₂ := tendsto_axial hν hS hf hu ht' hl.1 (m := fun i => 2*u i) two_pos
    (tendsto_const_nhds.congr fun i => by
      rw [Nat.cast_mul,Nat.cast_two,mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (hu i)).ne'])
  obtain ⟨i,hi⟩ := (Tendsto.eventually_lt h₁ (h₂.const_mul 4)
    (by linarith only [hd Q hQ hp])).exists
  rw [mul_left_comm (4:ℝ)] at hi
  have hp' : 0 < factor ν S f (u i) (hu i) := sq_pos_of_pos (probeUnit ν S f _).property
  exact (not_imp.mp (hh (k i))).2 (le_of_mul_le_mul_left hi.le hp')

theorem all_positive_of_visible (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hd : ∀ Q ∈ clusterLaws ν S f, 0 < line Q 1 → line Q 1 < 4 * line Q 2)
    (hQ : Q ∈ clusterLaws ν S f) : 0 < line Q 1 := by
  obtain ⟨c,hc,hb⟩ := density_of_visible hν hS hf hd
  obtain ⟨v,hv,ht,hl⟩ := Equator.Law.reciprocal_cluster hν hS hf hQ
  exact axis_lower hν hS hf hv ht hl hc (ht.eventually hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
