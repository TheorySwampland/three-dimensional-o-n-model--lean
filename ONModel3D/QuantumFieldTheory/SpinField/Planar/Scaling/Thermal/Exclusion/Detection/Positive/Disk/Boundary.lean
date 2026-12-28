module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Low

/-! A lower-tail estimate on the original angular law forces
strict positivity of the limiting reference in the physical cone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs

open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Cross.Plane (State)
open Split (Mask)
open Disk.Cone (Realizes Member Separates)

variable {ι : Type*} {u : Ultrafilter ι} {d : ι → ℕ} {S : ∀ i, Mask (d i)}
  {hd : ∀ i, 1 ≤ d i} {P : Fiber} {F : Frame P (u : Filter ι)}

open Positive.Cross (Space)
open Split (Light)
open Mixing (PositivePlane)

variable {r : P.E} {v : ι → State} {z : Space} {Z : ι → Space} {x y o : P.E}

def LowerTail (u : Ultrafilter ι) (v : ι → State) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ i in u, vacuum.real (low (v i) δ) ≤ ε^2

theorem external_pair (hz : Tendsto (fun i => dist (Z i) (F.lift i x)) (u : Filter ι) (𝓝 0))
    (hv : Realizes F v y) :
    Tendsto (fun i => ⟪Z i,Cross.Plane.embed (v i)⟫_ℝ) (u : Filter ι) (𝓝 ⟪x,y⟫_ℝ) := by
  have ha := Cross.inner_move (F.product y x) hv (F.norm x)
  have hb : Tendsto (fun i => ⟪F.lift i x,Cross.Plane.embed (v i)⟫_ℝ)
      (u : Filter ι) (𝓝 ⟪x,y⟫_ℝ) := by
    rw [real_inner_comm y x]
    exact ha.congr fun _ => real_inner_comm ..
  exact Cross.inner_move hb hz hv.norm

theorem LowerTail.separates {χ : P.Charge} (hl : LowerTail u v)
    (hv : Realizes F v r) (ho : Realizes F (fun _ => origin) o)
    (hw : ∀ᶠ i in u, Light (v i)) (hs : Separates P o)
    (hp : PositivePlane F) (hc : Mixing.Order P χ) : Separates P r := by
  intro z hz he
  obtain ⟨Z,hZ,hz'⟩ := hp z hz
  have hn : Tendsto (fun i => ‖Z i‖) (u : Filter ι) (𝓝 ‖z‖) := by
    refine (F.norm z).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hz')
    rw [dist_comm,Real.dist_eq,dist_eq_norm]
    exact abs_norm_sub_norm_le ..
  refine hs z hz (le_antisymm ?_ ((hc.dual _).mp hz _
    (ho.positive hp hc (.of_forall fun _ => Split.light_origin))))
  by_contra! h
  let ε := ⟪z,o⟫_ℝ / (‖z‖ + 1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨δ,hd,hh⟩ := hl ε hε
  have ht : ⟪z,o⟫_ℝ ≤ ‖z‖ * ε + δ⁻¹ * ⟪z,r⟫_ℝ := by
    refine le_of_tendsto_of_tendsto (external_pair hz' ho)
      ((hn.mul_const ε).add ((external_pair hz' hv).const_mul δ⁻¹)) ?_
    filter_upwards [hh,hZ,hw] with i hi hj hk
    exact low_estimate hd hε.le hk hi hj
  rw [he,mul_zero,add_zero] at ht
  have hm : ε * (‖z‖ + 1) = ⟪z,o⟫_ℝ := div_mul_cancel₀ _ (by positivity)
  linarith only [ht,hm,hε]

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
