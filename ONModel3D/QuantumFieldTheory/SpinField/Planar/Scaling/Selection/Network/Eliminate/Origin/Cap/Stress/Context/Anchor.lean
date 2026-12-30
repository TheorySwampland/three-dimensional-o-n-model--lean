module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Reaction
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A conformal field which vanishes at the position of a magnetic mark.
Its charge on this mark is given by the divergence at the mark. -/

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

variable {V : Point 2 → Point 2}

def primaryRate (Δ : ℝ) (V : Point 2 → Point 2) (x : Point 2) : ℝ :=
  Δ/3 * ∑ i, jac V x i i

def anchor (V : Point 2 → Point 2) (q : Panel) (i j : Fin 3) : ℝ :=
  fderiv ℝ collar q.2 (axis i) * V q.2 j

theorem base_reach : dist base base ≤ reach := by rw [dist_self]; exact reach_pos.le

theorem origin_small (k : Fin 1) : ‖(0 : Config 2 1) k‖ < small := by
  simp only [Pi.zero_apply,norm_zero]
  exact small_pos

theorem origin_injective : Function.Injective (0 : Config 2 1) := fun _ _ _ => Subsingleton.elim _ _

theorem Stress.anchor_charge (h : Stress s T) (w : Word) (l : Fin (w.length+1) → Fin 2)
    (hv : ContDiff ℝ ∞ V) (hk : Killing V) (hz : V base = 0) :
    (∫ y in shell, ∑ i, ∑ j, (fderiv ℝ collar y (axis i) * V y j) *
      evaluate (magneticExtension (normalizedKernel Q)) Δ l y (join w (0 : Config 2 1) base) (T i j).val) =
      primaryRate Δ V base * normalizedKernel Q _ l (join w (0 : Config 2 1) base) := by
  have he := h.charges l (join_injective w origin_injective origin_small base_reach) hv hk
    collar.contDiff collar.hasCompactSupport (mask_flat w origin_small base_reach)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [collar_gradient hy])]
  refine Eq.trans ?_ (he.trans ?_)
  · refine integral_congr_ae (.of_forall fun y => Finset.sum_congr rfl fun i _ => ?_)
    rw [Planar.Stress.WardFlux.Single.current,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [active_entry]
    unfold values
    ring
  · rw [Fin.sum_univ_add]
    simp [mask,Fin.append_left,Fin.append_right,localAction,join,hz,primaryRate]

theorem anchor_continuous (hv : ContDiff ℝ ∞ V) (i j : Fin 3) : Continuous fun q : Panel => anchor V q i j :=
  (((show ContDiff ℝ ∞ ⇑collar from collar.contDiff).continuous_fderiv (by simp)).clm_apply
    continuous_const).comp continuous_snd |>.mul ((continuous_apply j).comp (hv.continuous.comp continuous_snd))

/-- The shell integral for the stationary mark has no time dependence. -/
theorem Scene.reproduces_anchor (S : Scene hν s T W κ M δ m X U K Λ) (l : Fin 2)
    (hv : ContDiff ℝ ∞ V) (hk : Killing V) (hz : V base = 0) :
    Reproduces Q Δ W (fun _ => base) (anchor V) (MvPolynomial.X (l,0))
      (primaryRate Δ V base • place base (MvPolynomial.X (l,0))) := by
  let z : Config 2 1 := 0
  let i₀ : Fin 1 → Fin 2 := fun _ => l
  have hm : (MvPolynomial.X (l,0) : Table) = monic i₀ z := by simp [monic,i₀,z]
  rw [hm]
  intro w
  let L := Fin.append w.label i₀
  let g := magneticExtension (normalizedKernel Q)
  let a (i j : Fin 3) (q : Panel) := weight₀ Δ w * evaluate g Δ L q.2 (join w z base) (T i j).val
  refine ⟨a,fun i j q hq => insert_join S.templates w i₀ origin_injective origin_small base_reach hq.2 i j,?_⟩
  have hi := join_injective w origin_injective origin_small base_reach
  have hc : ContinuousOn (panelWork (anchor V) a) panel := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (anchor_continuous hv i j).continuousOn.mul ?_
    intro q hq
    have h₁ := evaluate_smooth s.geometry.conformal s.geometry.bounded (T i j).property.1 L
      (p := (q.2,join w z base)) (shell_injective w origin_injective origin_small base_reach hq.2)
    exact (continuousAt_const.mul (h₁.continuousAt.comp (f := fun q : Panel => (q.2,join w z base))
      (continuous_snd.prodMk continuous_const).continuousAt)).continuousWithinAt
  have hq (r : ℝ) : (∫ y in shell, panelWork (anchor V) a (r,y)) =
      weight₀ Δ w * (primaryRate Δ V base * normalizedKernel Q _ L (join w z base)) := by
    rw [← S.stress.anchor_charge w L hv hk hz,← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only [panelWork,anchor,a,g]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (mul_left_comm _ _ _).symm
  rw [panel_integral hc,map_smul,real_inner_smul_left,
    test_monic s w i₀ origin_injective origin_small (reach_near base_reach) hi]
  simp_rw [hq]
  rw [setIntegral_const,Real.volume_real_Icc]
  simp only [sub_zero,zero_le_one,max_eq_left,one_smul]
  exact mul_left_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
