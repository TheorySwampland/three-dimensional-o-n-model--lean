module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Limit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The sum over the roots. The strain of a stream paired with the lattice
tensor and a product of moving windows converges to the integral over the
place of the tensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Stress (position strain)
open Stress.Fixed (Observable contraction)
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net (Quadrature.tile Quadrature.position_tendsto Quadrature.limit)
open Stress.Shear.Net.Law
open Stress.Shear.Net.Law.Limit (Motion)
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Selection.Observation.Estimate.Discrete.Change (net_translates)
open Selection.Observation.Estimate.Discrete (Raw)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential pairing velocity)
open Selection.Observation.Estimate.Ward.Radial (cell)
open Selection.Observation.Estimate.Ward.Detector (point)
open QFTInfra.LatticeMaximalCorrelation renaming shift → move
open Law (measured)
open scoped Topology

variable {ν : Grid.Law} {S : LatticeFamily} {z : Spacing → Spacing} {μ : FieldLaw 2} {n : ℕ → ℕ}
    {a : Spacing} {M : ℝ} (W : Grid.Window) (H : Grid.Marks) (k : ℕ)
    {m : ℕ} (l : Fin m → Fin 2) {g : ℕ → Fin m → RealTest} {f : Fin m → RealTest}
    {P : Potential}

/-- The work of a stream against a tensor with real entries. -/
def work (P : Potential) (T : Point 2 → Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∫ x, ∑ i, ∑ j, strain (velocity P) x i j * T x i j

theorem strain_continuous (P : Potential) (i j : Fin 3) :
    Continuous fun x => strain (velocity P) x i j := by
  have h (i j : Fin 3) : Continuous fun x => fderiv ℝ (velocity P i) x (Pi.single j 1) :=
    (((velocity P i).smooth ⊤).continuous_fderiv (by simp)).clm_apply continuous_const
  exact ((h j i).add (h i j)).div_const 2

theorem strain_zero {x : Point 2} (hx : ∀ i, x ∉ tsupport ⇑(velocity P i)) (i j : Fin 3) :
    strain (velocity P) x i j = 0 := by
  have h (i j : Fin 3) : fderiv ℝ (velocity P i) x (Pi.single j 1) = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ (hx i),zero_apply]
  change (fderiv ℝ (velocity P j) x (Pi.single i 1) + fderiv ℝ (velocity P i) x (Pi.single j 1)) / 2 = 0
  rw [h,h,add_zero,zero_div]

private theorem double {X : Type*} [MeasurableSpace X] {ρ : Measure X} (c : Fin 3 → Fin 3 → ℝ)
    {F : Fin 3 → Fin 3 → X → ℝ} (hF : ∀ i j, Integrable (F i j) ρ) :
    (∫ x, ∑ i, ∑ j, c i j * F i j x ∂ρ) = ∑ i, ∑ j, c i j * ∫ x, F i j x ∂ρ := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hF i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hF i j).const_mul _]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

theorem measured_eq (hν : IsFreeBoundaryState betaChi ν) (hg : 4 ≤ (k:ℝ)) (hM : 1 ≤ M) {p : ℕ}
    (hp : 0 < p) (ha : 4 ≤ (p:ℝ)*a.val) (P : Potential) (R : Finset Site) {Y : Observable}
    (hY : Continuous Y) :
    measured ν (Grid.Net.reading W ν H k ((p:ℝ)*a.val) M) P p R Y =
      ∑ v ∈ R, (mesh p).val^3 * ∑ i, ∑ j, strain (velocity P) (position (mesh p) v) i j *
        ((p:ℝ)^3 * ∫ σ, move v (fun σ => Grid.Net.reading W ν H k ((p:ℝ)*a.val) M σ i j) σ * Y σ
          ∂ν.toMeasure) := by
  have hp' : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨r,hr⟩ := exists_nat_ge ‖v‖
  have hi (i j : Fin 3) : Integrable (fun σ => move v
      (fun σ => Grid.Net.reading W ν H k ((p:ℝ)*a.val) M σ i j) σ * Y σ) ν.toMeasure :=
    (net_translates hν W H hg ha hM r v (mem_box_norm.mpr hr) i j).inBox.memLp.integrable_mul
      (memLp_continuous hY)
  have he (σ : SpinConfiguration 2) : move v (cell (Grid.Net.reading W ν H k ((p:ℝ)*a.val) M) P p v) σ * Y σ =
      ∑ i, ∑ j, strain (velocity P) (position (mesh p) v) i j *
        (move v (fun σ => Grid.Net.reading W ν H k ((p:ℝ)*a.val) M σ i j) σ * Y σ) := by
    change contraction _ _ * _ = _
    rw [contraction,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  have hs : (∫ σ, move v (cell (Grid.Net.reading W ν H k ((p:ℝ)*a.val) M) P p v) σ * Y σ ∂ν.toMeasure) =
      ∑ i, ∑ j, strain (velocity P) (position (mesh p) v) i j *
        ∫ σ, move v (fun σ => Grid.Net.reading W ν H k ((p:ℝ)*a.val) M σ i j) σ * Y σ ∂ν.toMeasure := by
    exact (integral_congr_ae (.of_forall he)).trans (double _ hi)
  refine hs.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mesh_val hp]
  field_simp

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hn : Tendsto n atTop atTop)
    (hl : HasFieldLimit atTop (fun u => law ν S z (mesh (n u))) μ)
    {T : Point 2 → Fin 3 → Fin 3 → Stress.Shear.Net.Space μ} (hT : Reads ν S z μ n W H k a M T)
    (hg : 4 ≤ (k:ℝ)) (hM : 1 ≤ M)

include hν hS hn hl hT hg hM in
theorem measured_limit (hm : ∀ i, Motion (fun u => g u i) (f i))
    (hP : ∀ i, HasCompactSupport ⇑(velocity P i)) {R : ℕ → Finset Site}
    (hR : ∀ᶠ u in atTop, ∀ v ∉ R u, ∀ i j, strain (velocity P) (position (mesh (n u)) v) i j = 0) :
    Tendsto (fun u => measured ν (Grid.Net.reading W ν H k ((n u:ℝ)*a.val) M) P (n u) (R u)
        (product S z (mesh (n u)) l (g u))) atTop
      (𝓝 (work P fun x i j => ∫ ω, T x i j ω * product₀ l f ω ∂μ.toMeasure)) := by
  let E := ⋃ i, tsupport ⇑(velocity P i)
  have hE : IsCompact E := isCompact_iUnion fun i => hP i
  let I (u : ℕ) (v : Site) (i j : Fin 3) : ℝ := (n u:ℝ)^3 * ∫ σ, move v
    (fun σ => Grid.Net.reading W ν H k ((n u:ℝ)*a.val) M σ i j) σ *
      product S z (mesh (n u)) l (g u) σ ∂ν.toMeasure
  let F (u : ℕ) (v : Site) : ℝ :=
    ∑ i, ∑ j, strain (velocity P) (position (mesh (n u)) v) i j * I u v i j
  have hzero (u : ℕ) (v : Site) (hv : position (mesh (n u)) v ∉ E) : F u v = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [strain_zero (fun i hi => hv (Set.mem_iUnion.mpr ⟨i,hi⟩)),zero_mul]
  have hℓ : ∀ᶠ u in atTop, 4 ≤ (n u:ℝ)*a.val :=
    ((tendsto_natCast_atTop_atTop.comp hn).atTop_mul_const a.property).eventually_ge_atTop 4
  obtain ⟨D,hD⟩ := product_moment l hν hS hl hm
  let B := Grid.entryPrice W k 2 * a.val⁻¹^3 * M^24
  have hB : 0 ≤ B := by
    have := Grid.entryPrice_pos W hg 2
    have : 0 ≤ a.val⁻¹ := inv_nonneg.mpr a.property.le
    positivity
  have hstrain : ∃ C, ∀ x i j, |strain (velocity P) x i j| ≤ C := by
    have hb (i j : Fin 3) : ∃ C, ∀ x, |strain (velocity P) x i j| ≤ C := by
      obtain ⟨C,hC⟩ := hE.exists_bound_of_continuousOn (strain_continuous P i j).continuousOn
      refine ⟨max C 0,fun x => ?_⟩
      by_cases hx : x ∈ E
      · exact (hC x hx).trans (le_max_left ..)
      rw [strain_zero fun i hi => hx (Set.mem_iUnion.mpr ⟨i,hi⟩),abs_zero]
      exact le_max_right ..
    choose C hC using hb
    refine ⟨∑ i, ∑ j, |C i j|,fun x i j => ((hC i j x).trans (le_abs_self _)).trans ?_⟩
    exact (Finset.single_le_sum (f := fun j => |C i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |C i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  obtain ⟨C,hC⟩ := hstrain
  have hbound : ∀ᶠ u in atTop, ∀ v, ‖F u v‖ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, C * (B * √D) := by
    filter_upwards [hℓ,hn.eventually (eventually_gt_atTop 0),hD] with u h₁ h₂ h₃ v
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => ?_))
    have h := entry_moment W H k hν hg hM h₂ h₁ v i j
    have hb := pair_bound hB h.1 (memLp_continuous (product_continuous (z := z) l hS (mesh (n u))
      fun i => (hm i).support u)) h.2 h₃
    rw [norm_mul]
    refine mul_le_mul (hC _ _ _) ?_ (norm_nonneg _) ((abs_nonneg _).trans (hC 0 0 0))
    rw [Real.norm_eq_abs]
    unfold I
    rw [← integral_const_mul]
    simpa only [mul_assoc] using hb
  have hvan : Vanishing fun u => mesh (n u) := Response.mesh_vanishing.comp hn
  have hlim (x : Point 2) : Tendsto (fun u => F u (Quadrature.tile (mesh (n u)) x)) atTop
      (𝓝 (∑ i, ∑ j, strain (velocity P) x i j * ∫ ω, T x i j ω * product₀ l f ω ∂μ.toMeasure)) := by
    have hx := Quadrature.position_tendsto hvan x
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact (((strain_continuous P i j).tendsto x).comp hx).mul
      (weak_product W H k l hν hS hn hl hT hg hM hm hx i j)
  have h := Quadrature.limit hvan hE F _ (.of_forall hzero) hbound hlim
  have he : (∫ x in E, ∑ i, ∑ j, strain (velocity P) x i j * ∫ ω,
      T x i j ω * product₀ l f ω ∂μ.toMeasure) =
      work P fun x i j => ∫ ω, T x i j ω * product₀ l f ω ∂μ.toMeasure := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [strain_zero (fun i hi => hx (Set.mem_iUnion.mpr ⟨i,hi⟩)),zero_mul]
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [hℓ,hn.eventually (eventually_gt_atTop 0),hR] with u h₁ h₂ h₃
  rw [measured_eq W H k hν hg hM h₂ h₁ P (R u) (product_continuous l hS _ fun i => (hm i).support u)]
  refine tsum_eq_sum fun v hv => ?_
  have h₀ : F u v = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [h₃ v hv i j,zero_mul]
  rw [h₀,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
