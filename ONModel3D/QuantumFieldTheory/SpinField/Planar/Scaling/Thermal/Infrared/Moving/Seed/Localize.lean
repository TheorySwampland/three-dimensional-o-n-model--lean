module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Seed.Entry
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Positive
import Mathlib.Topology.UrysohnsLemma

/-! Localize an integrated sign test on the collision-free chart of
the incoming word. Only continuity at the chosen point is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Seed

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial (Good)
open Stress.Insertion.Radial.Buffer (mass)
open Dose.Neutral.Dipole (vacuum)
open Dose.Neutral.Fourier (cosine)
open Uniqueness.Rank.Radial Angular
open Angular.Initial (Region)
open Angular.Double (wedge)
open scoped Topology InnerProductSpace

variable {K : Critical.Interaction.Kernel 2} {Δ : ℝ} {n : ℕ} {a : Sheet}
    {R : Region a} {κ : Location → ℝ}

open Angular.Response (point WindowWeight)
open Stress.Insertion.Radial (good_open)
variable {ι : Type*} {l : Filter ι} [l.NeBot] {A : Response.Data ι}
    {x : Dose.Leg.Magnetic K Δ}

theorem nonneg_at {F : Config 2 n → ℝ} {z : Config 2 n} (hz : Good z)
    (hf : ContinuousAt F z)
    (ht : ∀ v : Config 2 n → ℝ, WindowWeight v → (∀ y, 0 ≤ v y) →
      (∀ y ∈ tsupport v, Good y) →
        Integrable (fun y => v y * F y) ∧ 0 ≤ ∫ y, v y * F y) : 0 ≤ F z := by
  by_contra! hn
  let U := (interior {y | F y < F z / 2} ∩ {y | Good y}) ∩ Metric.ball z 1
  have hU : IsOpen U := (isOpen_interior.inter (good_open _)).inter Metric.isOpen_ball
  have h : z ∈ U := by
    refine ⟨⟨mem_interior_iff_mem_nhds.mpr ?_,hz⟩,Metric.mem_ball_self zero_lt_one⟩
    exact hf.tendsto.eventually_lt_const (by linarith)
  have hc : IsCompact (closure U) := (isCompact_closedBall z 1).of_isClosed_subset
    isClosed_closure (closure_minimal (Set.inter_subset_right.trans Metric.ball_subset_closedBall)
      Metric.isClosed_closedBall)
  obtain ⟨v,hv,h₁,h₀⟩ := exists_tsupport_one_of_isOpen_isClosed hU hc
    (isClosed_singleton (x := z)) (Set.singleton_subset_iff.mpr h)
  have hw : WindowWeight ⇑v := ⟨v.continuous,hc.of_isClosed_subset (isClosed_tsupport _)
    (hv.trans subset_closure),fun y hy j => ⟨(hv hy).1.2.2.1 j,(hv hy).1.2.2.2 j⟩⟩
  obtain ⟨hi,hp⟩ := ht v hw (fun y => (h₀ y).1) (fun _ hy => (hv hy).1.2)
  have hpos : 0 < ∫ y, v y :=
    v.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hw.compact
      (fun y => (h₀ y).1) (x := z) ((h₁ (Set.mem_singleton z)).trans_ne one_ne_zero)
  have hle : (∫ y, v y * F y) ≤ (F z / 2) * ∫ y, v y := by
    rw [← integral_const_mul]
    refine integral_mono hi
      ((v.continuous.integrable_of_hasCompactSupport hw.compact).const_mul _) fun y => ?_
    by_cases hy : y ∈ tsupport ⇑v
    · rw [mul_comm (F z / 2)]
      exact mul_le_mul_of_nonneg_left (interior_subset (hv hy).1.1).le (h₀ y).1
    simp [image_eq_zero_of_notMem_tsupport hy]
  exact (hp.trans hle).not_gt (mul_neg_of_neg_of_pos (by linarith) hpos)

theorem basic (h : Response.Source l A x) (g : Dose.Leg.Geometry K Δ) (a : Sheet) :
    0 ≤ ⟪wedge (vacuum K Δ) x,Initial.basic K Δ a⟫_ℝ := by
  let X := wedge (vacuum K Δ) x
  let Y (z : Config 2 a.n) := ⟪X,wedge (vacuum K Δ) (point K Δ a.q z)⟫_ℝ
  have hm : Y a.z = a.mass Δ * ⟪X,Initial.basic K Δ a⟫_ℝ := by
    unfold Y
    rw [Response.point_value,Sheet.value_eq,← Double.bundle_apply,map_smul,
      real_inner_smul_right,Double.bundle_apply]
    rfl
  refine (mul_nonneg_iff_of_pos_left (Lattice.sheet_mass_pos Δ a)).mp ?_
  rw [← hm]
  refine nonneg_at a.good ?_ ?_
  · exact tendsto_const_nhds.inner (𝕜 := ℝ) (Double.wedge_limit tendsto_const_nhds
      (Response.point_continuousAt g a.q a.good).tendsto)
  intro v hv hv₀ hv'
  have hr := h.constant_report (q := a.q) g hv hv'
  refine ⟨hr.integrable,ge_of_tendsto hr.limit ?_⟩
  filter_upwards [h.sign] with i hi
  refine integral_nonneg fun z => ?_
  by_cases hz : z ∈ tsupport v
  · refine mul_nonneg (hv₀ z) ?_
    let b : Sheet := ⟨a.n,a.q,z,hv' z hz⟩
    have he := hi _ (Response.square_cut (A.probe i) b)
    simpa only [map_neg,neg_nonpos] using he
  simp [image_eq_zero_of_notMem_tsupport hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Seed
end
