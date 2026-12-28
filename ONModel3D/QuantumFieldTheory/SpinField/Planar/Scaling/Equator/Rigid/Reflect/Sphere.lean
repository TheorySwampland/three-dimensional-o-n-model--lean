module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Upper
import Mathlib.Tactic.Linarith

/-! A patch at a tuple fixed by inversion exists at every order.
The global comparison in the original lattice unit follows at every
separated configuration, including those at order two. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect

open Critical Critical.Interaction Collision Filter NonGaussian Threshold QFTInfra.Foundation
open FirstZero.Ball (Away)
open UniqueCFT.Kelvin (positions)
open Stress.Fusion.Charge (signs)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {η : ℝ}
    {m : ℕ} {x : Config 2 (m+m)}

theorem sphere (n : ℕ) :
    ∃ x : Config 2 n, Function.Injective x ∧ Away x ∧ positions x = x := by
  let t (i : Fin n) := ((i.val : ℝ) + 1) / ((n : ℝ) + 1)
  have ht : StrictMono t := fun _ _ h => div_lt_div_of_pos_right
    (add_lt_add_left (Nat.cast_lt.mpr h) _) (by positivity)
  let x : Config 2 n := fun i => ![t i, Real.sqrt (1 - t i ^ 2), 0]
  have hs (i : Fin n) : UniqueCFT.sqLength (x i) = 1 := by
    have hil : t i ≤ 1 := (div_le_one (by positivity)).mpr
      (add_le_add_left (Nat.cast_le.mpr i.isLt.le) _)
    have h₀ : 0 ≤ 1 - t i ^ 2 :=
      sub_nonneg.mpr (pow_le_one₀ (by unfold t; positivity) hil)
    simp [x, UniqueCFT.sqLength, dotProduct, Fin.sum_univ_succ, ← sq, Real.sq_sqrt h₀]
  refine ⟨x, fun _ _ e => ht.injective (congrFun e 0), ?_, ?_⟩
  · intro i hi
    have h := hs i
    rw [hi] at h
    simp [UniqueCFT.sqLength] at h
  funext i
  rw [positions, UniqueCFT.Kelvin.inv, UniqueCFT.radius_sq, hs, inv_one, one_smul]

variable (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0)

include hg hν hS hp

theorem Test.complete (h : Test ν) (hi : Function.Injective x) (hz : Away x) :
    Tendsto (fun j => defect ν x j / (axial ν (j+1) / 2) ^ m) atTop (𝓝 0) := by
  have hM := (test_iff hν hS hp hg).mp h
  simp_rw [← defect_eq hν]
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  obtain ⟨k, Q, hk, hl, _⟩ := probe_extract hν hS hp (vanishing hu)
  have hQ : Q ∈ clusterLaws ν S p := ⟨_, (vanishing hu).subseq hk, hl.1⟩
  have ha := sites_along hg hν hS hp (hu.comp hk.tendsto_atTop) hl.1
  obtain ⟨_, hs, hc⟩ := (measured_iff hν hS hp).mp hM Q hQ
  have hK : Conformal (normalizedKernel Q) (index Q) := by
    rw [index_eq hg hν hS hp hQ hs]
    exact normalized_conformal hc
  have he : channel (normalizedKernel Q) (signs m m) (positions x) =
      FirstZero.Ball.weight (index Q) x * channel (normalizedKernel Q) (signs m m) x := by
    rw [channel, channel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have ht : normalizedKernel Q (m+m) l (positions x) =
        FirstZero.Ball.weight (index Q) x * normalizedKernel Q (m+m) l x :=
      (hK _ l x hi).2 hz
    rw [ht, mul_left_comm]
  exact ⟨k, (sub_eq_zero.mpr he) ▸ channel_limit ha hi hz⟩

theorem upper_iff : Upper ν ↔ Measured ν S p := by
  rw [← test_iff hν hS hp hg]
  refine ⟨fun h => h.test hg hν hS hp, ?_⟩
  intro h m _
  obtain ⟨x, hx, hz, he⟩ := sphere (m+m)
  refine ⟨x, hx, hz, he, ?_⟩
  filter_upwards [near hz, (UniqueCFT.isOpen_distinct_config _).eventually_mem hx] with y h₀ hi
  intro ε hε
  filter_upwards [(h.complete hg hν hS hp hi h₀).eventually_le_const hε] with j hj
  exact (div_le_iff₀ (pow_pos (half_pos (axial_pos hν _)) m)).mp hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect
