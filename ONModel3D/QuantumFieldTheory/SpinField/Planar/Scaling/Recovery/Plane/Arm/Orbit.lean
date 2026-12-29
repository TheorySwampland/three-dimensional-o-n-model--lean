module

public import UniqueCFT.Analysis.Modular.Algebra
import UniqueCFT.Geometry.Wedge.Translation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! Uniformly bounded commutant operators converge strongly when their values
on a cyclic vector converge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Orbit

open ContinuousLinearMap Filter
open UniqueCFT.Modular (Cyclic)
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D A : VonNeumannAlgebra H} {Ω : H} {T : H →L[ℂ] H}

theorem tendsto_strong {ι : Type*} {l : Filter ι} {R : ι → H →L[ℂ] H} {C : ℝ}
    (hcy : Cyclic A Ω) (hT : T ∈ A.commutant) (hR : ∀ᶠ i in l, R i ∈ A.commutant)
    (hbound : ∀ᶠ i in l, ‖R i‖ ≤ C)
    (hΩ : Tendsto (fun i => R i Ω) l (𝓝 (T Ω))) :
    ∀ x : H, Tendsto (fun i => R i x) l (𝓝 (T x)) := by
  let Z (i : ι) := R i - T
  have hZ : ∀ᶠ i in l, Z i ∈ A.commutant := hR.mono fun i hi => sub_mem hi hT
  have hZΩ : Tendsto (fun i => Z i Ω) l (𝓝 0) := tendsto_sub_nhds_zero_iff.mpr hΩ
  have horbit (B : H →L[ℂ] H) (hB : B ∈ A) :
      Tendsto (fun i => Z i (B Ω)) l (𝓝 0) := by
    have h := (B.continuous.tendsto 0).comp hZΩ
    rw [map_zero] at h
    apply h.congr'
    filter_upwards [hZ] with i hi
    exact DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hi B hB) Ω
  intro x
  apply tendsto_sub_nhds_zero_iff.mp
  change Tendsto (fun i => Z i x) l (𝓝 0)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let L := max (C + ‖T‖) 1
  have hL : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨_,⟨B,rfl⟩,hx⟩ := Metric.mem_closure_iff.mp (hcy x) _ (div_pos (half_pos hε) hL)
  have hx' : L * ‖x-B.val Ω‖ < ε/2 := by
    rw [dist_eq_norm] at hx
    simpa only [mul_comm] using (lt_div_iff₀ hL).mp hx
  filter_upwards [(horbit B.val B.property).norm.eventually_lt_const
    (by rw [norm_zero]; exact half_pos hε),hbound] with i hi hRi
  have hb : ‖Z i‖ ≤ L := (norm_sub_le _ _).trans
    ((add_le_add hRi le_rfl).trans (le_max_left _ _))
  have hd : ‖Z i x - Z i (B.val Ω)‖ ≤ L * ‖x-B.val Ω‖ := by
    rw [← map_sub]
    exact ((Z i).le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  refine (dist_triangle _ (Z i (B.val Ω)) _).trans_lt ?_
  simp only [dist_eq_norm,sub_zero]
  exact (add_lt_add (hd.trans_lt hx') hi).trans_eq (add_halves ε)

theorem mem_of_tendsto_vacuum {ι : Type*} {l : Filter ι} [l.NeBot]
    {R : ι → H →L[ℂ] H} {C : ℝ} (hcy : Cyclic A Ω) (hT : T ∈ A.commutant)
    (hD : ∀ᶠ i in l, R i ∈ D) (hR : ∀ᶠ i in l, R i ∈ A.commutant)
    (hbound : ∀ᶠ i in l, ‖R i‖ ≤ C)
    (hΩ : Tendsto (fun i => R i Ω) l (𝓝 (T Ω))) :
    T ∈ D :=
  UniqueCFT.Geometry.Wedge.mem_of_strong hD (tendsto_strong hcy hT hR hbound hΩ)

theorem mem_of_approximation {C : ℝ} (hcy : Cyclic A Ω) (hT : T ∈ A.commutant)
    (h : ∀ ε > (0 : ℝ), ∃ R ∈ D, R ∈ A.commutant ∧ ‖R‖ ≤ C ∧ ‖T Ω-R Ω‖ < ε) :
    T ∈ D := by
  choose R hD hR hbound hdist using fun n : ℕ => h (1 / ((n : ℝ)+1)) (by positivity)
  apply mem_of_tendsto_vacuum (l := atTop) hcy hT (Eventually.of_forall hD)
    (Eventually.of_forall hR) (Eventually.of_forall hbound)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [dist_comm,dist_eq_norm]
  exact (hdist n).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Orbit
end
