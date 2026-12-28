module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Deficit.Marginal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Joint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Cluster
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Normalization

/-! Exclusion of the Newton two-point law on each interacting
cluster. A pure power at separated points already suffices for the
strict lower bound. The scaling version recovers its amplitude as
the value of the first component on the unit axis. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open Equator.Magnetic (kernel)
open Equator.Rigid (line)
open scoped Topology

variable {Q : FieldLaw 2} {M : MomentFamily 2} {K : Kernel 2} {C c Δ : ℝ}

theorem not_newton (h : Readings K) (hc : Chart K) (ha : FirstZero.Ball.Analytic K)
    (hm : RepresentsMoments Q M) (hk : RepresentsSeparated M K)
    (hs : ∀ g, IsQuartet g → fourthCumulant Q (EuclideanSpace.single 0 1) g < 0) (c : ℝ) :
    ¬ Newton K c := by
  obtain ⟨x,hx,hn⟩ := loss_ne_zero hm hk hs
  exact fun ht => hn (loss_zero h hc ht ha hx)

theorem strict_of_power (hw : WindowEstimate Q 0 C) (hC : 0 ≤ C) (hm : RepresentsMoments Q M)
    (hk : RepresentsSeparated M K) (hc : 0 < c)
    (hp : ∀ x y : Point 2, x ≠ y → pair K x y = c * Collision.powerKernel Δ x y)
    (hn : ¬ Newton K c) : 1/2 < Δ := by
  refine lt_of_le_of_ne (coarse_of_pair hw hC hm hk hc hp) fun he => hn ?_
  intro x y hxy
  rw [hp _ _ hxy,Collision.powerKernel,← he,show -2*(1/2:ℝ) = -1 by norm_num,
    Real.rpow_neg (Collision.radius_pos (sub_ne_zero.mpr hxy)).le,Real.rpow_one,
    div_eq_mul_inv]

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest}

theorem stationary_window (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) : ∃ C : ℝ, 0 < C ∧ WindowEstimate Q 0 C := by
  have hv := (cluster_unit hν hS hf hQ).2
  obtain ⟨a,ha,hl⟩ := hQ
  let hi := Mesh.input_of_free hν
  let z := varianceUnit ν hi.positive.twoPoint_nonneg
  have hF := Mesh.normalized_of_lattice (lattice_scaled hS z)
  obtain ⟨k,ρ,_,_,hk,_,_,hρ⟩ := hi.arbitrary_mesh hF a ha
  have hw : HasFieldLimit atTop (fun j => law ν S z ((a ∘ k) j)) ρ := hρ.convergence
  have hn : ρ.toMeasure ≠ Measure.dirac (0 : Field 2) := by
    intro hz
    have hx := hρ.nondegenerate.2 0 f hf
    rw [hz,integral_dirac] at hx
    simp at hx
  obtain ⟨r,rfl⟩ := (multiple_on_mesh hS (probe_pos hν hS hf) (ha.subseq hk) hw.1 hn
    (hl.comp hk.tendsto_atTop) hv).symm
  have ht := windowEstimate_of_limit hi.reflected hi.symmetric (lattice_scaled hS z)
    (ha.subseq hk) hw 0
  exact ⟨_,mul_pos (pow_pos r.property 2) gridDecayConstant_pos,window_smul ht _⟩

theorem stationary_readings (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) : Readings (kernel Q) := by
  obtain ⟨a,ha,hl⟩ := hQ
  refine ⟨fun _ => betaChi, fun i => (probeUnit ν S f (a i)).val,
    fun i => Collision.cell (a i),fun _ => Threshold.betaChi_pos.le,?_⟩
  intro n x hx
  have he := StatisticalMechanics.free_unique hν Threshold.free_at_chi
  change Tendsto (fun i => (probeUnit ν S f (a i)).val ^ n *
    spinMoment (XY.freeState betaChi) (fun _ => 0) (Collision.cell (a i) ∘ x)) atTop _
  rw [← he]
  exact Equator.Magnetic.sample_limit hν hS hf ha hl (fun _ => 0) hx
    (Y := fun _ => x) tendsto_const_nhds

theorem no_coulomb (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (hng : HasNonGaussianMarginal Q)
    (c : ℝ) : ¬ Newton (kernel Q) c := by
  obtain ⟨_,_,hm,hk,ha⟩ := Equator.Magnetic.reconstructs hν hS hf hQ
  exact not_newton (stationary_readings hν hS hf hQ) (Equator.Rigid.joint_chart hν hS hf hQ)
    ha hm.1 hk (strict_of_marginal hν hS hf hQ hng _
      ((PiLp.norm_single 2 (β := fun _ : Fin 2 => ℝ) 0 1).trans norm_one)) c

theorem dimension_of_pair (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (hng : HasNonGaussianMarginal Q) (hc : 0 < c)
    (hp : ∀ x y : Point 2, x ≠ y → kernel Q 2 ![0,0] ![x,y] = c * Collision.powerKernel Δ x y) :
    1/2 < Δ := by
  obtain ⟨C,hC,hw⟩ := stationary_window hν hS hf hQ
  obtain ⟨_,_,hm,hk,_⟩ := Equator.Magnetic.reconstructs hν hS hf hQ
  exact strict_of_power hw hC.le hm.1 hk hc hp (no_coulomb hν hS hf hQ hng c)

theorem range_of_axis (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (hng : HasNonGaussianMarginal Q)
    (ha : ∀ t : ℝ, 0 < t → line Q t = t ^ (-2*Δ) * line Q 1) :
    Δ ∈ Set.Ioo (1/2 : ℝ) (3/2) := by
  have hp (x y : Point 2) (hxy : x ≠ y) :
      kernel Q 2 ![0,0] ![x,y] = line Q 1 * Collision.powerKernel Δ x y := by
    rw [Equator.Rigid.radial hν hS hf hQ hxy,ha _ (Collision.radius_pos (sub_ne_zero.mpr hxy)),
      mul_comm]
    rfl
  have hc : 0 < line Q 1 := by
    refine lt_of_le_of_ne (Equator.Rigid.line_order hν hS hf hQ one_pos le_rfl).1 ?_
    intro he
    apply no_coulomb hν hS hf hQ hng 0
    intro x y hxy
    rw [pair,hp x y hxy,← he,zero_mul,zero_div]
  refine ⟨dimension_of_pair hν hS hf hQ hng hc hp,?_⟩
  by_contra! hd
  obtain ⟨j,hj⟩ := ((summable_line hν hS hf hQ).tendsto_atTop_zero.eventually_lt_const hc).exists
  let r := ((16:ℝ)^j)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hu : 1 ≤ r ^ 3 * r ^ (-2*Δ) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hr]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr' (by push_cast; linarith only [hd])
  apply hj.not_ge
  change line Q 1 ≤ r ^ 3 * line Q r
  rw [ha r hr,← mul_assoc]
  exact le_mul_of_one_le_left hc.le hu

theorem dimension (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (hng : HasNonGaussianMarginal Q)
    (hs : Scales Q Δ) : 1/2 < Δ :=
  (range_of_axis hν hS hf hQ hng (Δ := Δ) fun _ => scaled_line hν hS hf hQ hs).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb
