module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fix a dilation fitting every inner word in the central
region, then a still smaller common spacing for the independent
compressed letters. The approximated points remain separated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu

open Filter
open scoped Topology

open Critical Network Network.Flow
open Network.Flow.Slot (scale)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed nearest phase phase_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Recovery.Layer.Match
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Placement (Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ r : ℝ} {η : Wide}
    {m j n : ℕ}

structure Size (F : Frame κ) (r : ℝ) (j n : ℕ) : Prop where
  positive : 0 < r
  small : r ≤ 1/6
  inner : (scale F j).val ≤ r/4
  narrow : (scale F n).val ≤ 1/6
  separate : (scale F n).val ≤ (scale F j).val * (F.protect * F.ends.unit.val)

theorem exists_size (hf : Fit F) (hr : 0 < r) (hr' : r ≤ 1/6) :
    ∃ j n, Size F r j n := by
  have hb : 1 < F.ratio.val := by nlinarith only [hf.ratio,hf.protect]
  have ht : Tendsto (fun j => (scale F j).val) atTop (𝓝 0) := by
    simp only [Slot.scale_val]
    exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hb)
  obtain ⟨j,hj⟩ := (ht.eventually_le_const (by positivity : 0 < r/4)).exists
  obtain ⟨n,hn,hn'⟩ := ((ht.eventually_le_const (by norm_num : (0:ℝ) < 1/6)).and
    (ht.eventually_le_const (mul_pos (scale F j).property
      (mul_pos hf.pos F.ends.unit.property)))).exists
  exact ⟨j,n,hr,hr',hj,hn,hn'⟩

def picked (r s : ℝ) (m : ℕ) (x : Point 2) := node m ((s/r) • x)

def location (r s : ℝ) (m : ℕ) (x : Point 2) :=
  r • Stair.point m (picked r s m x).val

variable (b : Size F r j n)
include b

variable {ι : Type} {l : Filter ι}

theorem Size.limit {M : ι → ℕ} (hm : Tendsto (fun i => (width (M i):ℝ)) l atTop)
    {x : Point 2} (hx : QFTInfra.Foundation.radius x < 1/2) :
    Tendsto (fun i => location r (scale F j).val (M i) x) l (𝓝 ((scale F j).val • x)) := by
  have hr := b.positive
  have hs := (scale F j).property
  have hu : (scale F j).val / r ≤ 1/4 :=
    (div_le_iff₀ hr).mpr (by linarith only [b.inner])
  have hv : ‖((scale F j).val/r) • x‖ ≤ 1/8 := by
    rw [norm_smul_of_nonneg ((div_pos hs hr).le)]
    exact (mul_le_mul hu ((Current.Multiple.norm_le_radius x).trans hx.le)
      (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hh := (node_limit hm hv).const_smul r
  rw [smul_smul,mul_div_cancel₀ _ hr.ne'] at hh
  exact hh

theorem Size.distinct (hu : u < 1/2) {x y : Point 2}
    (hxy : 2 * (F.protect * F.ends.unit.val) < QFTInfra.Foundation.radius (x-y)) :
    (scale F n).val*u + (scale F n).val*u <
      ‖(scale F j).val • x - (scale F j).val • y‖ := by
  rw [← smul_sub,norm_smul_of_nonneg (scale F j).property.le]
  have ht : F.protect * F.ends.unit.val < ‖x-y‖ := by
    linarith only [hxy,Current.Multiple.radius_le_norm (x-y)]
  exact (show (scale F n).val*u + (scale F n).val*u ≤ (scale F n).val by
    linarith only [mul_lt_mul_of_pos_left hu (scale F n).property]).trans_lt
    (b.separate.trans_lt (mul_lt_mul_of_pos_left ht (scale F j).property))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
