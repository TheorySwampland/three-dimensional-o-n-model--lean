module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Family
import ONModel3D.StatisticalMechanics.Stiffness.Walk.Ball
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! Exterior magnetic cylinders can be placed beyond a larger
rational neighborhood. The angular gap at this radius permits
the finite-record comparison for the whole observed region. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar

open Filter MeasureTheory StatisticalMechanics Critical NonGaussian Metric QFTInfra.Foundation
open Recovery (location Cut)
open Recovery.Block
open Recovery.Strong.Mesh (field)
open Recovery.Strong.Exterior (Cylinder)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {K E : Set (Point 2)} {hK : IsCompact K} {s v : ℝ}

theorem outside (hK : IsCompact K) (hs : 0 < s) (hE : IsClosed E)
    (he : E ⊆ (closure (thickening s K))ᶜ) :
    ∃ q : ℚ, s < q ∧ E ⊆ (thickening q K)ᶜ := by
  rw [closure_thickening hs] at he
  have hh : cthickening s K ⊆ Eᶜ := fun _ hx hy => he hy hx
  obtain ⟨δ,hδ,hd⟩ := hK.cthickening.exists_thickening_subset_open hE.isOpen_compl hh
  rw [thickening_cthickening hδ hs.le] at hd
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_add_of_pos_left s hδ)
  exact ⟨q,hq,fun _ hx hy => hd (thickening_mono hq'.le _ hy) hx⟩

theorem gap (hK : IsCompact K) (ha : Vanishing a) (hv : s < v) :
    Distance.Gap (fun n => location (a n) ⁻¹' thickening s K)
      (fun n => (location (a n) ⁻¹' thickening v K)ᶜ) := by
  obtain ⟨M,r,hr,hs⟩ := scale hK ha hv
  refine ⟨(M+2)*8,fun n => r n/4,?_⟩
  filter_upwards [hr.eventually_ge_atTop 4,hs] with n hn ht
  obtain ⟨_,_,hb,hc⟩ := ht
  rw [← coe_band hK,← coe_band hK]
  refine ⟨by omega,.inl ?_,?_⟩
  · intro x hx
    have hu : (M+2)*r n ≤ (M+2)*8*(r n/4) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    have he := Stiffness.Walk.mem_ball.mp (hb hx)
    rw [dist_zero_right] at he
    exact mem_box_norm.mpr (he.trans (Nat.cast_le.mpr hu))
  intro x hx y hy
  have hu : (3*r n : ℕ) < dist y x :=
    lt_of_not_ge (fun h => hy (hc x hx (Stiffness.Walk.mem_ball.mpr h)))
  rw [dist_comm,dist_eq_norm] at hu
  exact (show (12:ℝ)*(r n/4 : ℕ) ≤ (3*r n : ℕ) by
    exact_mod_cast (show 12*(r n/4) ≤ 3*r n by omega)).trans hu.le

theorem Stable.error (hs : Stable hK ν a atTop s) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (ha : Vanishing a) (h : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) (hs' : 0 < s)
    {b : ℕ → Cut} (hb : Generates (thickening s K) μ b)
    {Y : Field 2 → ℝ} (hY : Cylinder (closure (thickening s K))ᶜ Y)
    (hy : ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) :
    Union.Error ν S z a (fun n (_ : Fin 1) => location (a n) ⁻¹' thickening s K)
      (fun _ => b) Y := by
  obtain ⟨E,hE,he,hy'⟩ := Union.support hY
  obtain ⟨q,hq,hq'⟩ := outside hK hs' hE.isClosed he
  let B := fun n => (location (a n) ⁻¹' thickening q K)ᶜ
  have hc : Contains (thickening s K) a (fun n => location (a n) ⁻¹' thickening s K) :=
    fun _ hf => .of_forall fun _ => Set.preimage_mono hf.2
  have ho := Distance.of_noisy hν hS isOpen_thickening hc hb ha h hμ (hs.noisy hν ha hq)
  refine Refresh.sequence (D := fun _ => thickening s K) (T := fun n _ => B n) (B := B)
    hν hS ?_ (.of_forall fun _ _ => Set.Subset.rfl) (fun _ => hb) (fun _ => hc)
    (fun _ => gap hK ha hq) (fun _ => ho) hY.continuous.measurable
    (fun x => (abs_of_nonneg (hy x).1).trans_le (hy x).2) ?_
  · exact .of_forall fun _ _ _ hij => (hij (Subsingleton.elim ..)).elim
  exact .of_forall fun n => (Recovery.Strong.Magnetic.local_lattice hS z (a n) hy').mono
    (Set.preimage_mono hq')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar
