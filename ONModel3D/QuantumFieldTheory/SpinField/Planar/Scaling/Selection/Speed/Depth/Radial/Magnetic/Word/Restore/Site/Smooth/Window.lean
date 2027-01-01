module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Smooth.Mass
import Mathlib.Tactic.Linarith

/-! A nonnegative one-leg window in a punctured ball differs from its mass
times any one-point state there by at most a fixed multiple of the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Reference MeasureTheory Filter Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry (interaction_radius radius_smul radius_pos)
open Critical.Interaction (Kernel UnitTwoPoint)
open Insertion.Radial (state Good inv_radius axisTime radius_axisTime)
open Chain.Scale.Report.Gain.Joining
open Spherical (Hall Data)
open Network.Diagram (radius_triangle radius_distance_comm)
open scoped RealInnerProductSpace Topology Classical

variable {μ : FieldLaw 2} {K : Kernel 2} {δ L : ℝ} {i : Fin 2}
    {x y : Point 2} {X Y : Config 2 1} (s : Data μ K δ)

open Recovery.Layer.Match
open Multiple.Expansion.Window (Valid placeTest placeTest_apply placeTest_support placeTest_compact window)
open Shear.Net.Window (mass)
variable {ψ φ : RealTest} {Q : FieldLaw 2} {r : Spacing}

open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (radial radial_eq)

structure Concentrated (φ : RealTest) (L : ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ φ z
  compact : HasCompactSupport ⇑φ
  small : L ≤ 1/2
  support : ∀ z ∈ tsupport ⇑φ, z ≠ 0 ∧ radius z ≤ L

def singleton (φ : RealTest) (i : Fin 2) : Block :=
  ⟨1,fun _ => i,fun _ => φ⟩

theorem Concentrated.valid (h : Concentrated φ L) (i : Fin 2) : (singleton φ i).valid := by
  refine ⟨fun _ => h.compact,fun _ z hz => ?_,?_⟩
  · obtain ⟨hn,hr⟩ := h.support z hz
    exact ⟨hn,hr.trans_lt (by linarith only [h.small])⟩
  intro j k hjk
  exact (hjk (Subsingleton.elim (show Fin 1 from j) k)).elim

include s in
theorem window_error (hu : UnitTwoPoint K δ) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (h : Concentrated φ L) (hx : Good X) (ha : radius (X 0) ≤ L) (i : Fin 2) :
    ‖radial K δ (singleton φ i) - probeMass φ • stateAt K δ i X‖ ≤
      probeMass φ * (16 * L) := by
  let w := mass (fun _ : Fin 1 => φ)
  let v := stateAt K δ i X
  have hw : Integrable w := mass_integrable (fun _ => h.compact)
  have hm : (∫ Y, w Y) = probeMass φ := by
    unfold w
    rw [mass_total,Fin.prod_univ_one]
  have ht : Integrable (fun Y => w Y • stateAt K δ i Y) :=
    Multiple.Expansion.Window.integrable s.conformal _ (h.valid i)
  rw [radial_eq s.conformal (h.valid i)]
  change ‖(∫ Y, w Y • stateAt K δ i Y) - probeMass φ • v‖ ≤ _
  rw [← hm,← integral_smul_const,← integral_sub ht (hw.smul_const v)]
  refine (norm_integral_le_of_norm_le (hw.mul_const (16*L)) (.of_forall fun Y => ?_)).trans_eq
    (integral_mul_const _ _)
  by_cases hb : w Y = 0
  · simp [hb]
  have hb' : φ (Y 0) ≠ 0 := by rwa [← mass_single φ Y]
  obtain ⟨hn,hr⟩ := h.support _ (subset_tsupport _ (Function.mem_support.mpr hb'))
  have hq : Good Y := good_single hn (hr.trans_lt (by linarith only [h.small]))
  have hp : 0 ≤ w Y := (h.nonneg _).trans_eq (mass_single φ Y).symm
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (state_distance s hu hd hd' hq hx h.small hr ha i) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
