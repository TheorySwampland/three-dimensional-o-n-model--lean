module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Circle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For a box charge all scales above two to one enclosing ball. The integral decays as the inverse fourth power and leaves a volume cost without a logarithm of the diameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel

open Finset Filter Network Network.Flow MeasureTheory
open Network.Volume (Space ball_volume unitVolume unitVolume_pos)
open Acceleration.Support (Carrier Fiber)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open QFTInfra.Foundation (Point radius)
open scoped Classical Topology ENNReal

variable {κ : Type} {F : Frame κ} {u r : ℝ} {m : ℕ}
    (hf : 1 ≤ F.protect) (hu : u ≤ 1)

open Set Metric
open Network.Volume (omega balls density mass dist_center)
open Seed.Cap.Occupied.Belt (integral_bound)

theorem upper_ball {ι : Type} [Fintype ι] {z : ι → Point 2} {s : ι → ℝ} {R : ℝ}
    (hs : ∀ i, 0 < s i) (hR : 2 ≤ R) (hz : ∀ i, 2 * ‖z i‖ ≤ R) :
    omega z s R ≤ omega z s 2 + R^3 * unitVolume := by
  have h₀ : 0 < R := two_pos.trans_le hR
  have hi := Volume.integrable z s R hs
  have hv : IntegrableOn (fun t : ℝ => (t^4)⁻¹) (Ioc 2 R) :=
    (((continuousOn_id.pow 4).inv₀ fun t (ht : t ∈ Icc 2 R) =>
      (pow_pos (two_pos.trans_le ht.1) 4).ne').integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  let U := ball (0 : Space) (2*R)
  have hU (t : ℝ) (ht : t ∈ Ioc 2 R) : balls z s t ⊆ U := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_iUnion.mp hx
    have hd := dist_triangle x (Volume.center (z i)) (Volume.center 0)
    rw [dist_center,sub_zero] at hd
    change dist x (Volume.center (z i)) < t at hi
    change dist x (Volume.center 0) < 2*R
    linarith only [hd,hi,ht.2,(Current.Multiple.radius_le_norm _).trans (hz i)]
  unfold omega
  rw [← Ioc_union_Ioc_eq_Ioc zero_le_two hR,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc (hi.mono_set (Ioc_subset_Ioc_right hR))
      (hi.mono_set (Ioc_subset_Ioc_left zero_le_two))]
  refine add_le_add le_rfl (le_trans ?_
    ((mul_le_mul_of_nonneg_left (integral_bound two_pos hR)
      (show 0 ≤ volume.real U from measureReal_nonneg)).trans_eq ?_))
  · rw [← integral_const_mul]
    refine setIntegral_mono_on (hi.mono_set (Ioc_subset_Ioc_left zero_le_two)) (hv.const_mul _)
      measurableSet_Ioc ?_
    intro t ht
    rw [density,Volume.mass,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (measureReal_mono (hU t ht) measure_ball_lt_top.ne) (by positivity)
  rw [show volume.real U = (2*R)^3 * unitVolume from ball_volume _ (by positivity)]
  ring

def coverRadius (r : ℝ) (m : ℕ) := 4 * (1+|r|) * (2*(m:ℝ)+1)

theorem radius_two (r : ℝ) (m : ℕ) : 2 ≤ coverRadius r m := by
  unfold coverRadius
  linarith only [abs_nonneg r,Nat.cast_nonneg (α := ℝ) m,
    mul_nonneg (abs_nonneg r) (Nat.cast_nonneg m)]

include hf hu in
theorem in_ball (w : Fiber F u r (box m)) (i : Fin w.val.1) :
    ‖(w.val.2 i).center‖ ≤ 1 + |r| * m := by
  obtain ⟨x,hx,hx'⟩ := w.property.2.2 i
  have hp := mul_nonneg (zero_le_one.trans hf) ((w.val.2 i).last_pos F.ratio_ge).le
  refine (norm_le_norm_sub_add _ (r • embed x)).trans (add_le_add ?_ ?_)
  · exact (le_add_of_nonneg_right hp).trans (hx'.le.trans hu)
  rw [norm_smul,Real.norm_eq_abs,embed_norm]
  exact mul_le_mul_of_nonneg_left (Critical.mem_box_norm.mp hx) (abs_nonneg _)

include hf hu in
theorem box_breadth (w : Fiber F u r (box m)) :
    breadth F.ratio.val w.val.2 ≤ coverRadius r m := by
  refine breadth_le (zero_le_two.trans (radius_two ..)) (fun i => ?_) (fun i j => ?_)
  · obtain ⟨x,hx,hx'⟩ := w.property.2.2 i
    have ht := le_mul_of_one_le_left ((w.val.2 i).last_pos F.ratio_ge).le hf
    exact ht.trans ((le_add_of_nonneg_left (norm_nonneg ((w.val.2 i).center - r • embed x))).trans
      (hx'.le.trans (hu.trans (one_le_two.trans (radius_two ..)))))
  refine (Current.Multiple.radius_le_norm _).trans ?_
  unfold coverRadius
  linarith only [in_ball hf hu w i,in_ball hf hu w j,norm_sub_le (w.val.2 i).center (w.val.2 j).center,
    abs_nonneg r,Nat.cast_nonneg (α := ℝ) m,mul_nonneg (abs_nonneg r) (Nat.cast_nonneg m)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
