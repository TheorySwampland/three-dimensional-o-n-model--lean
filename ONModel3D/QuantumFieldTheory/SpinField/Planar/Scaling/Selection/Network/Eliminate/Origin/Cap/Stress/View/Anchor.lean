module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Observer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.AnchorBound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Translate
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The flux defects for a field fixing the marked point are uniform over its support. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

section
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
    {W : Fin 3 → Fin 3 → Table} {κ M δ : ℝ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

variable {V : Point 2 → Point 2}

theorem View.reproduces_anchor (S : View hν F p s T W κ M δ R₀ Λ) (l : Fin 2)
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

end

section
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
    {W : Fin 3 → Fin 3 → Table} {κ M δ : ℝ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

variable {V : Point 2 → Point 2} {R d : ℝ} {z : Config 2 n} {x : Point 2}

theorem View.anchor_bound (S : View hν F p s T W κ M δ R₀ Λ) (h : Clearing R₀ x z R)
    (hV : ContDiff ℝ ∞ V) (hk : Killing V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d : ℝ}, 0 < d → 2*d < R → d ≤ 1 →
      ∀ (η : Fin n → Mark) (l : Fin 2),
        |d * primaryRate Δ V x * lone Λ Δ W η z (.inl l) x -
          effect Λ Δ W η z x d (fun _ => base) (anchor (frameField V x d)) (.inl l)| ≤ C*d^3 := by
  obtain ⟨A,r,hA,hr,ha⟩ := single_calm_view S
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

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
