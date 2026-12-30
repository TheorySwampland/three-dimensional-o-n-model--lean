module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Insert
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord.Continuity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Force
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! A uniform bound times the compactly supported spatial weights dominates
the limit from a finite stress table to a point insertion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element

open Critical Filter MeasureTheory NonGaussian Metric Set QFTInfra.Foundation
open Critical.Rotation (Plane)
open Axis.Purity.Insert (Grid Column)
open Axis.Probe (Letter)
open Axis.Margin.PlaneWord (continuous_spatialWeight spatialWeight_zero)
open Planar.Stress.WardFlux (entry)
open Planar.Stress.Insertion.Radial.Mirror (active_entry)
open Selection.Network.Mobius (Table Inner)
open Selection.Network.Mobius.Table (value monic Clean)
open Selection.Network.Eliminate.Origin.Cap.Traction (insert_word place_ball)
open scoped Topology

variable {m n : ℕ} {s : Fin m → ℝ} {d : Fin n → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} {g : Grid hν U t} (X : Column g)

private theorem entry_at (k : Fin 3) (l : Fin n → Fin 2) {z : Point 2} {x : Config 2 n}
    (hi : Function.Injective x) (hz : ∀ i, x i ≠ z) :
    Tendsto (fun e => value (normalizedKernel g.Q) (Table.place z (X.entry k e) * monic l x))
      (𝓝[>] (0:ℝ)) (𝓝 (entry (G X) l x k 0 z)) := by
  have hw : X.table k 0 ∈ Clean (Inner 0 Table.unit) :=
    Table.clean_mono (Table.inner_mono (by linarith only [Table.unit_pos])) (X.templates.clean k 0)
  have h : Function.Injective (Fin.cons z x : Config 2 (n+1)) :=
    Fin.cons_injective_iff.mpr ⟨by rintro ⟨i, he⟩; exact hz i he, hi⟩
  rw [G, active_entry]
  exact insert_word X.system (X.tensor k 0).property.1 hw (X.templates.low k 0) l h

private theorem weight_ok (Q : FieldLaw 2) (L : Fin m → Letter) (B : Fin n → Letter) :
    Continuous (wt Q L B) ∧ Integrable (wt Q L B) := by
  have hc : Continuous (wt Q L B) := continuous_const.mul
    (continuous_spatialWeight (fun i => (β L B i).plane_smooth.continuous))
  refine ⟨hc, hc.integrable_of_hasCompactSupport ?_⟩
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ_pi (fun i => (β L B i).plane_compact)) fun x hx => ?_
  by_contra h
  exact hx (by rw [wt, spatialWeight_zero h, mul_zero])

theorem stress_limit (hs : ∀ i, 0 ≤ s i) (hi : Function.Injective s)
    (ht : ∀ i, 0 ≤ d i) (hj : Function.Injective d)
    (L : Fin m → Letter) (B : Fin n → Letter) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (k : Fin 3) (z : ℂ) :
    Tendsto (fun e => ∫ y, wt g.Q L B y * value (normalizedKernel g.Q)
        (Table.place (planePoint z) (X.entry k e) * monic (l L B) (Y s d a b y)))
      (𝓝[>] (0:ℝ)) (𝓝 (∫ y, wt g.Q L B y * entry (G X) (l L B) (Y s d a b y) k 0 (planePoint z))) := by
  obtain ⟨r, hr, hsep⟩ := uniform_gap hs hi ht hj ha hb z
  obtain ⟨C, _, hc⟩ := insertion_bound X k (l L B) hr
  obtain ⟨hw, hw'⟩ := weight_ok g.Q L B
  have hx := Y_injective hs hi ht hj (add_pos ha hb)
  have he : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ 2*e < r := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with e he
    exact ⟨he.1, by linarith only [he.2]⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖wt g.Q L B y‖ * C)
    (he.mono fun e he' => ?_) (he.mono fun e he' => .of_forall fun y => ?_)
    (hw'.norm.mul_const _) (.of_forall fun y => ?_)
  · refine (hw.mul (continuous_iff_continuousAt.mpr fun y => ?_)).aestronglyMeasurable
    have hv (i) : Y s d a b y i ∉ ball (planePoint z) r := by
      have h := hsep y i.succ 0 (Fin.succ_ne_zero i)
      simp only [Fin.cons_succ, Fin.cons_zero] at h
      exact fun h' => by linarith only [hr, h, mem_ball.mp h']
    have h := tends_value g (place_ball (X.clean k he'.1 he'.2)) (l L B) (hx y) hv
      ((continuous_Y s d a b).tendsto y)
    simp only [mul_comm _ (Table.place _ _)] at h
    exact h
  · rw [norm_mul, Real.norm_eq_abs (value _ _)]
    exact mul_le_mul_of_nonneg_left (hc e he'.1 he'.2 _ _ (hsep y)) (norm_nonneg _)
  · exact (entry_at X k (l L B) (hx y) (Y_away hs ht ha hb z y)).const_mul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element
