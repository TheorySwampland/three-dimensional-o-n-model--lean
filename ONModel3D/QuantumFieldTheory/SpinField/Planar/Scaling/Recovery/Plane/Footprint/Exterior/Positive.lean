module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sides
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reduce.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Zero-plane readings have bounded cylinder approximations with
compact support strictly above time zero. On each sufficiently fine
mesh this support lies in one finite box and stays above a fixed height. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior.Positive

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open NonGaussian (betaChi)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord normal thickness)
open Scaling.Selection.Letter.Packet.Field.Plane.Projection (upper strip)
open Strong.Magnetic (Window info info_le info_mono)
open Strong.Exterior (Cylinder)
open scoped Topology RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}

private theorem readable_future (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    {x : Lp ℝ 2 μ.toMeasure} (hx : x ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure) :
    AEStronglyMeasurable[info Plane.future] x μ.toMeasure := by
  have ht : Tendsto thickness atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hu : Tendsto (fun n (_ : Fin 3) => -thickness n) atTop (𝓝 (0 : Point 2)) :=
    tendsto_pi_nhds.mpr (fun _ => by simpa only [neg_zero, Pi.zero_apply] using ht.neg)
  have hd (n : ℕ) (y : Point 2) :
      y ∈ upper normal (0-thickness n) ↔ y-(fun _ => -thickness n) ∈ Plane.future := by
    change 0-thickness n < y 0 ↔ 0 < y 0 - -thickness n
    constructor <;> intro h <;> linarith only [h]
  have hp := Plane.Level.translated (Plane.stationary hν hS ha hl) hu hd
  exact hp.recover (fun _ => info_le _) (fun n => iInf_le_of_le n
    (info_mono (show strip normal 0 (thickness n) ⊆ upper normal (0-thickness n)
      from Set.inter_subset_left))) (mem_lpMeas_iff_aestronglyMeasurable.mp hx) (Lp.memLp x)

private theorem compact_global {U : Set (Point 2)} {Y : Field 2 → ℝ} (h : Cylinder U Y) :
    Cylinder Set.univ Y ∧
      ∃ K : Set (Point 2), IsCompact K ∧ K ⊆ U ∧ Measurable[info K] Y := by
  obtain ⟨s,P,rfl⟩ := h
  let K : Set (Point 2) := ⋃ i : ↥s, tsupport ⇑i.val.val
  let e : Window U ↪ Window Set.univ :=
    ⟨fun f => ⟨f.val,f.property.1,Set.subset_univ _⟩,
      fun _ _ h => Subtype.ext (congrArg (fun f : Window Set.univ => f.val) h)⟩
  let s' := s.map e
  let restrict (w : ↥s' → ℝ) (i : ↥s) : ℝ :=
    w ⟨e i.val,Finset.mem_map_of_mem e i.property⟩
  let Q := BoundedContinuousFunction.ofNormedAddCommGroup (fun w => P (restrict w))
    (P.continuous.comp (continuous_pi fun _ => continuous_apply _)) ‖P‖
    (fun _ => P.norm_coe_le_norm _)
  refine ⟨⟨s',Q,rfl⟩,K,isCompact_iUnion (fun i => i.val.property.1),
    Set.iUnion_subset (fun i => i.val.property.2),?_⟩
  have hm : Measurable[info K] (fun ω : Field 2 => s.restrict (Strong.Magnetic.record U ω)) := by
    exact @Measurable.of_eval (Field 2) ↥s (fun _ => ℝ) (info K) _ _ fun i =>
      Strong.Magnetic.evaluate i.val.property.1
        (Set.subset_iUnion (fun j : ↥s => tsupport ⇑j.val.val) i)
  exact P.continuous.measurable.comp hm

theorem approximate (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (x : Lp ℝ 2 μ.toMeasure) (hx : x ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Y : Field 2 → ℝ) (hY : Cylinder Set.univ Y) (K : Set (Point 2)),
      IsCompact K ∧ K ⊆ {z | 0 < z 0} ∧ Measurable[info K] Y ∧
      ‖x - (hY.memLp μ.toMeasure).toLp Y‖ ≤ ε := by
  obtain ⟨f,hf,hfx⟩ := readable_future hν hS ha hl hx
  obtain ⟨Y,hY,hy⟩ := Strong.Exterior.dense μ hf.measurable
    ((Lp.memLp x).ae_eq hfx) (pow_pos hε 2)
  obtain ⟨hY',K,hK,hplus,hYK⟩ := compact_global hY
  let g := (hY'.memLp μ.toMeasure).toLp Y
  have he : ‖x-g‖^2 = ∫ ω, (f ω-Y ω)^2 ∂μ.toMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub x g,hfx,(hY'.memLp μ.toMeasure).coeFn_toLp]
      with ω hsub hxf hg
    change g ω = Y ω at hg
    simp only [hsub,Pi.sub_apply,hxf,hg,Real.inner_apply,sq]
  exact ⟨Y,hY',K,hK,hplus,hYK,(sq_le_sq₀ (norm_nonneg _) hε.le).mp (he.trans_le hy.le)⟩

theorem lattice_support (hS : IsRawField S) (z : Spacing → Spacing) (ha : Vanishing a)
    {K : Set (Point 2)} (hK : IsCompact K) (hplus : K ⊆ {z | 0 < z 0})
    {Y : Field 2 → ℝ} (hY : Measurable[info K] Y) :
    ∃ s > (0:ℝ), ∃ N : ℕ, 1 ≤ N ∧ ∀ᶠ n in atTop,
      ∃ P : Finset Site, P ⊆ box (N * Hole.Reduce.radius a n) ∧
        (∀ y ∈ P, s ≤ (a n).val * (y 0 : ℝ)) ∧
        DependsOn (Y ∘ Strong.Mesh.field S z (a n)) (P : Set Site) := by
  have hheight : ∃ s > (0:ℝ), ∀ x ∈ K, s ≤ x 0 := by
    by_cases hne : K.Nonempty
    · obtain ⟨x,hx,hm⟩ := hK.exists_isMinOn hne (continuous_apply (0 : Fin 3)).continuousOn
      exact ⟨x 0,hplus hx,fun _ hy => hm hy⟩
    · exact ⟨1,one_pos,fun x hx => (hne ⟨x,hx⟩).elim⟩
  obtain ⟨s,hs,hheight⟩ := hheight
  obtain ⟨C,hC⟩ := hK.isBounded.exists_norm_le
  obtain ⟨N,hN⟩ := exists_nat_ge C
  refine ⟨s,hs,2*(N+1),by omega,?_⟩
  filter_upwards [(Hole.Reduce.radius_tendsto ha).eventually_ge_atTop 1] with n hn
  let hP := Current.Lattice.Identify.location_finite hK (a n)
  refine ⟨hP.toFinset,?_,fun y hy => hheight _ (hP.mem_toFinset.mp hy),?_⟩
  · have hn' : (1:ℝ) ≤ Hole.Reduce.radius a n := by exact_mod_cast hn
    have hR : (a n).val⁻¹ ≤ 2*(Hole.Reduce.radius a n : ℝ) := by
      have h : (a n).val⁻¹ < (Hole.Reduce.radius a n : ℝ)+1 := Nat.lt_floor_add_one _
      linarith only [h,hn']
    intro y hy
    refine Critical.mem_box_norm.mpr ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun j => ?_)
    rw [Int.norm_eq_abs]
    have H := (norm_le_pi_norm (location (a n) y) j).trans (hC _ (hP.mem_toFinset.mp hy))
    change ‖(a n).val * (y j : ℝ)‖ ≤ C at H
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (a n).property] at H
    calc
      _ ≤ ((N:ℝ)+1)*(a n).val⁻¹ := by
        rw [← div_eq_mul_inv]
        refine (le_div_iff₀ (a n).property).mpr ?_
        rw [mul_comm]
        linarith only [H,hN]
      _ ≤ ((N:ℝ)+1)*(2*(Hole.Reduce.radius a n : ℝ)) :=
        mul_le_mul_of_nonneg_left hR (by positivity)
      _ = _ := by push_cast; ring
  · rw [hP.coe_toFinset]
    exact Strong.Magnetic.local_lattice hS z (a n) hY

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior.Positive
end
