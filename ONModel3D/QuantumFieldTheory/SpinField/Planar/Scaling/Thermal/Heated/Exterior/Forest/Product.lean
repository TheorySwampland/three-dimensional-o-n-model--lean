module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Geometry

/-! Use the independent choice of colour on each nonempty remaining
piece when estimating its product on the original lattice. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest

open Filter MeasureTheory
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Thermal.Dose.Forest
open scoped Topology

open Critical NonGaussian Finset
open Thermal.Dose.Cumulant (Tree Low branch Near mark Separated)
open Thermal.Dose.Induction (fee fee_pos pay half_scale small_cost)
open Thermal.Dose.Prediction (radius scale scale_active scale_inactive shell_large shell_single)
open Thermal.Dose.Transport (Sharp Point Control body legs price)
open Stress.Fixed (prediction)

variable {I : Type} [Fintype I] [DecidableEq I]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ}
    {R M K k : ℕ} {a B η c D H U W : ℝ} {x : I → LatticeBond}
    {r : I → ℝ} {A : Finset I} {z : I}

open Thermal.Dose.Cumulant (leftover branch_pos)
open Thermal.Dose.Prediction (Cell pivot pivot_mem activeSet clear cell_card observe_shift)
open Thermal.Dose.Transport (cluster body_bounded body_depends)
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate (Cost)

variable [Nonempty I] {g : I → I}

theorem product (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (hk : 0 < k) (ha : 0 ≤ a) (hc : 0 < c) (hH : 0 ≤ H) (hU : 0 ≤ U)
    (hD : 1 ≤ D) (hd : c*H*W ≤ D) (hu : U*W ≤ D)
    (hw : Control ν a W) (hs : Sharp ν T M R K k a H) (hp : Point ν T M R K U)
    (hc' : ∀ m ≥ k, Cost betaChi (box (4*m)) (box m) (cubeWall (4*m)) c)
    (hB : 1 ≤ B) (hb : 64 * (k:ℝ) ≤ B) (hη : 0 < η) (hr : Near R K x r)
    (hg : Separated K B η x r g)
    (q : I → Prop) [DecidablePred q] (j : Finset I → Fin 2) (s : Finset I) :
    ∃ t : Finset I → Dose.Cumulant.Tree I, (∀ A ∈ leftover g s, (t A).Fits A) ∧
      |∫ σ, ∏ A ∈ leftover g s, cluster ν T M R K x q true (j A) A σ ∂ν.toMeasure| ≤
        ∏ A ∈ leftover g s, (fee k η a D)^A.card * branch R a x r (t A) A := by
  let E := activeSet k B η x r g s
  let F (A : Cell g s) := body ν T M R K x q true (j A.val) A.val (pivot A)
  let m (A : Cell g s) := radius B η x r A.val
  let price (A : Finset I) (t : Dose.Cumulant.Tree I) := (fee k η a D)^A.card * branch R a x r t A
  have hf := fee_pos k η a (zero_lt_one.trans_le hD)
  have he (A : Cell g s) :
      ∃ t : Dose.Cumulant.Tree I, t.Fits A.val ∧
      (A ∈ E → c * prediction (F A) (m A) ≤ price A.val t) ∧
      (A ∉ E → ∀ σ, |F A σ| ≤ price A.val t) := by
    obtain ⟨t,ht,hy,hy'⟩ := local_prediction hν hR hk ha hc hH hU hD hd hu hw hs hp
      hb hη hr (cell_card hg A) (pivot_mem A) q (j A.val)
    exact ⟨t,ht,fun ha => hy (mem_filter.mp ha).2,
      fun ha => hy' (lt_of_not_ge fun h => ha (mem_filter.mpr ⟨mem_univ _,h⟩))⟩
  choose u hut hy hz using he
  let t := fun A => if h : A ∈ leftover g s then u ⟨A,h⟩ else Classical.arbitrary (Dose.Cumulant.Tree I)
  have ht (A : Cell g s) : t A.val = u A := dite_eq_left A.property
  have hl (A : Cell g s) : DependsOn (F A) (box (max 1 (m A)) : Set Site) := by
    refine body_depends (fun i hi => ?_)
    by_cases hh : k ≤ radius B η x r A.val
    · have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
      exact (le_mul_of_one_le_left (gap_pos ..).le hk').trans
        ((shell_large hk hb hh hi (pivot_mem A)).trans (Nat.cast_le.mpr (le_max_right ..)))
    have heq := shell_single hk hb (lt_of_not_ge hh) (pivot_mem A)
    have he' : i = pivot A := mem_singleton.mp (heq ▸ hi)
    rw [he']
    simp [gap]
  have h := Thermal.Dose.Prediction.product (I := Cell g s) (F := F)
    (Y := fun A => price A.val (u A)) hν hc (fun _ h => hc' _ (mem_filter.mp h).2)
    (clear s hk hB hg) (fun _ => body_bounded ..) hl
    (fun _ => mul_nonneg (pow_nonneg hf.le _) (branch_pos ..).le) hy hz
  refine ⟨t,fun A hA => ?_,?_⟩
  · rw [show t A = u ⟨A,hA⟩ from ht ⟨A,hA⟩]
    exact hut _
  simp only [F,body,observe_shift] at h
  simp_rw [← prod_coe_sort (leftover g s),ht]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest
