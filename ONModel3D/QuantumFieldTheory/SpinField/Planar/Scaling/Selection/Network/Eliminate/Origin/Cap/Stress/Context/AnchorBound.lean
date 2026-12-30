module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Anchor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The charge of a conformal field vanishing at the leading magnetic
mark, with a uniform remainder at small scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Equator.Rigid (normalizedKernel)
open Planar.Stress (magneticExtension magneticExtension_spin)
open Planar.Stress.Insertion.Radial (Space Primary Eigen Good Word vector vector_eq_state)
open Planar.Stress.Insertion.Radial.Mirror (evaluate evaluate_smooth active values active_entry)
open Planar.Stress.WardFlux
open Planar.Stress.WardFlux.Single
open Planar.Stress.Visible.Spin (Family)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology ContDiff RealInnerProductSpace

open Planar.Stress.Fixed (Observable)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ R₀ : ℝ} {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table} {κ M δ K : ℝ} {m : Mesh ν F p Q R₀} {X : ℕ → Observable} {U : Ultrafilter ℕ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

variable {V : Point 2 → Point 2} {R d : ℝ} {z : Config 2 n} {x : Point 2}

/-- The field relative to its value at the leading mark. -/
def frameField (V : Point 2 → Point 2) (x : Point 2) (d : ℝ) (y : Point 2) :=
  V (frameMap x d y) - V x

theorem frameField_smooth (hV : ContDiff ℝ ∞ V) (x : Point 2) (d : ℝ) :
    ContDiff ℝ ∞ (frameField V x d) := by
  unfold frameField frameMap
  fun_prop

theorem frameMap_deriv (x : Point 2) (d : ℝ) (y : Point 2) :
    HasFDerivAt (frameMap x d) (d • ContinuousLinearMap.id ℝ (Point 2)) y :=
  (((hasFDerivAt_id (𝕜 := ℝ) y).sub_const base).const_smul d).const_add x

theorem frameField_jac (hV : ContDiff ℝ ∞ V) (x : Point 2) (d : ℝ) (y : Point 2) (i j : Fin 3) :
    jac (frameField V x d) y i j = d * jac V (frameMap x d y) i j := by
  have h₁ := ((contDiff_pi.mp hV i).differentiable (by simp) (frameMap x d y)).hasFDerivAt
  have h₂ := (h₁.comp y (frameMap_deriv x d y)).sub_const (V x i)
  unfold jac
  change fderiv ℝ (fun z => ((fun y => V y i) ∘ frameMap x d) z - V x i) y (axis j) = _
  rw [h₂.fderiv,ContinuousLinearMap.comp_apply,smul_apply,
    ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]

theorem frameField_killing (hV : ContDiff ℝ ∞ V) (hk : Killing V) (x : Point 2) (d : ℝ) :
    Killing (frameField V x d) := by
  intro y
  obtain ⟨a,ha⟩ := hk (frameMap x d y)
  refine ⟨d*a,fun i j => ?_⟩
  rw [frameField_jac hV,frameField_jac hV,← mul_add,ha,mul_ite,mul_zero]

theorem primaryRate_frame (hV : ContDiff ℝ ∞ V) (Δ : ℝ) (x : Point 2) (d : ℝ) :
    primaryRate Δ (frameField V x d) base = d * primaryRate Δ V x := by
  simp only [primaryRate,frameField_jac hV,frameMap_base,← Finset.mul_sum]
  ring

theorem anchor_guided (hV : ContDiff ℝ ∞ V) (x : Point 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d ∈ Set.Icc (0:ℝ) 1, Guided (fun _ => base) (anchor (frameField V x d)) B := by
  have hc : Continuous fun q : ℝ × Panel => anchor (frameField V x q.1) q.2 := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    unfold anchor frameField frameMap
    have := hV.continuous
    exact ((collar_continuous i).comp (continuous_snd.comp continuous_snd)).mul
      ((continuous_apply j).comp (by fun_prop))
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod panel_compact).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|B|,abs_nonneg _,fun d hd =>
    ⟨continuous_const,fun _ _ => base_reach,fun i j =>
      (anchor_continuous (frameField_smooth hV _ _) i j).continuousOn,?_⟩⟩
  intro q hq i j
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (anchor (frameField V x d) q i) j).trans
    ((norm_le_pi_norm (anchor (frameField V x d) q) i).trans
      ((hB (d,q) ⟨hd,hq⟩).trans (le_abs_self _)))

theorem Scene.anchor_bound (S : Scene hν s T W κ M δ m X U K Λ) (h : Clearing R₀ x z R)
    (hV : ContDiff ℝ ∞ V) (hk : Killing V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d : ℝ}, 0 < d → 2*d < R → d ≤ 1 →
      ∀ (η : Fin n → Mark) (l : Fin 2),
        |d * primaryRate Δ V x * lone Λ Δ W η z (.inl l) x -
          effect Λ Δ W η z x d (fun _ => base) (anchor (frameField V x d)) (.inl l)| ≤ C*d^3 := by
  obtain ⟨A,r,hA,hr,ha⟩ := single_calm S
  obtain ⟨B,hB,hb⟩ := anchor_guided hV x
  obtain ⟨C,hC,hc⟩ := S.defect_bound h (mul_nonneg (abs_nonneg (primaryRate Δ V x)) hA) hB
  refine ⟨C,hC,fun {d} hd hd' h₁ η l => hc hd hd' h₁ (hb d ⟨hd.le,h₁⟩) η (.inl l)
    (D := fun a => (d * primaryRate Δ V x) • place base (seed Δ W a (.inl l))) ?_ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hr] with a he
    refine ⟨((ha a he.1 he.2.le (.inl l) base base_reach).smul _).mono ?_,?_⟩
    · rw [abs_mul,abs_of_pos hd]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) h₁) hA
    rw [← primaryRate_frame hV]
    exact S.reproduces_anchor l (frameField_smooth hV _ _) (frameField_killing hV hk _ _)
      (by rw [frameField,frameMap_base,sub_self])
  · have hh := (S.view_mark h hd hd' η (.inl l) base_reach).const_mul (d * primaryRate Δ V x)
    rw [frameMap_base,mul_left_comm (d * primaryRate Δ V x)] at hh
    simpa only [map_smul,smul_eq_mul] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
