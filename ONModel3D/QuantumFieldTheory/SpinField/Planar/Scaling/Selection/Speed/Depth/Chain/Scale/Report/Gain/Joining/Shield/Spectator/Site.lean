module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Endpoint.Resample
import Mathlib.Tactic.Positivity

/-! Resample each actual spin against an arbitrary exterior and combine the resulting representatives in disjoint boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open NonGaussian.Threshold (axial axial_pos axial_antitone boxDensity boxSum_mono)
open Equator.Window.Ramp.Budget.Plan.Scale (Growth growth_of_contact)
open Equator.Rigid (axialUnit axialUnit_exact)
open Stress.Fixed
open Stress.Fixed.Construction.Visible.Endpoint (face face_bound face_depends face_continuous hole)
open Thermal.Dose (arm)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {b : Spacing}
    {α C L H : ℝ} {q m : ℕ}

open Stress.Fixed.Construction.ContactGrid (spinWord)
open QFTInfra.Foundation (Point)
open Speed.Depth.Radial.Magnetic.Word
variable {P D : Set Site} {F : Observable} {K : ℝ} {n : ℕ}

theorem Local.mono (h : Local ν D F C) (hd : D ⊆ P) (hc : C ≤ K) : Local ν P F K := by
  obtain ⟨Y,he,hy⟩ := h
  exact ⟨Y,he.mono hd,fun σ => (hy σ).trans hc⟩

theorem Local.smul (h : Local ν P F K) (u : ℝ) : Local ν P (u • F) (|u| * K) := by
  obtain ⟨Y,he,hy⟩ := h
  refine ⟨_,he.smul u,fun σ => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hy σ) (abs_nonneg _)

theorem Local.sum {ι : Type} [Fintype ι] {X : ι → Observable} {M : ι → ℝ}
    (h : ∀ i, Local ν P (X i) (M i)) :
    Local ν P (∑ i, X i) (∑ i, M i) := by
  choose Y he hy using h
  refine ⟨_,Exchange.sum _ (fun i _ => he i),fun σ => ?_⟩
  rw [Finset.sum_apply]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => hy i σ)

theorem replace_one (hν : IsFreeBoundaryState betaChi ν) (x : Site) (d : Fin 2)
    (hq : 0 < q) :
    Exchange ν (move x (box q)) (fun σ => (σ x).val d) (face q x d) := by
  refine ⟨coordinate_bounded _ _,.of_continuous (face_continuous ..),
    fun _ _ h => congrArg (fun z : Spin 2 => z.val d) (h x (Shell.Arm.center ..)),
    face_depends hq _ _,fun Z hZ hz => ?_⟩
  exact (integral_gibbsAverage_mul (free_isGibbs hν) (Λ := hole q x)
    (coordinate_bounded _ _) hZ (fun σ η => hz fun y hy => dite_eq_right
      (fun h => hy (Stress.Fixed.Construction.Visible.Endpoint.hole_subset _ _ h)))).symm

theorem replace_word (hν : IsFreeBoundaryState betaChi ν) (x : Fin n → Site)
    (d : Fin n → Fin 2) (hq : 0 < q)
    (hd : Pairwise fun i j => Disjoint (move (x i) (box q)) (move (x j) (box q)))
    (hp : ∀ i, (move (x i) (box q) : Set Site) ⊆ P)
    (h : (axialUnit hν b).val * arm betaChi (box (q - 1)) 0 ≤ K) :
    Local ν P (spinWord (axialUnit hν) b d x) (K^n) := by
  let w := (axialUnit hν b).val
  let T := fun i => (move (x i) (box q) : Set Site)
  have he := Exchange.prod Finset.univ (D := T) (fun i _ j _ hij =>
    Finset.disjoint_coe.mpr (hd hij))
    (fun i _ => (replace_one hν (x i) (d i) hq).smul w)
  have hs : (⋃ i ∈ Finset.univ, T i) ⊆ P :=
    Set.iUnion_subset fun i => Set.iUnion_subset fun _ => hp i
  have hx : spinWord (axialUnit hν) b d x =
      ∏ i, w • (fun σ : SpinConfiguration 2 => (σ (x i)).val (d i)) := by
    funext σ
    rw [Finset.prod_apply]
    rfl
  rw [hx]
  refine ⟨_,he.mono hs,fun σ => ?_⟩
  rw [Finset.prod_apply,Finset.abs_prod]
  have hw : 0 < w := (axialUnit hν b).property
  refine (Finset.prod_le_prod₀ (g := fun _ => K) (fun i _ => abs_nonneg _)
    fun i _ => ?_).trans_eq (by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin])
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hw]
  exact (mul_le_mul_of_nonneg_left (face_bound ..) hw.le).trans h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
