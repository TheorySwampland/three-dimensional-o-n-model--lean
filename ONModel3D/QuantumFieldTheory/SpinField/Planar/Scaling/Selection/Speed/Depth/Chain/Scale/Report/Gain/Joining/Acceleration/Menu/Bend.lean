module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Follow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Round all points by the same map, including those appearing
in different template words. This lets the outer projection act
on the whole polynomial after cancellation of common terms. -/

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

open Mobius (Inner)
open Mobius.Table (Clean Converges push stretch)

def bend (r s : ℝ) (m : ℕ) (x : Point 2) :=
  r • Stair.point m (rounded m ((s/r) • x))

variable {ι : Type} {l : Filter ι}

theorem bend_limit {M : ι → ℕ} (hm : Tendsto (fun i => (width (M i):ℝ)) l atTop)
    {x : ι → Point 2} {z : Point 2} (hx : Tendsto x l (𝓝 z)) (hr : 0 < r) (s : ℝ) :
    Tendsto (fun i => bend r s (M i) (x i)) l (𝓝 (s • z)) := by
  let y := fun i => (s/r) • x i
  have ht : Tendsto (fun i => (width (M i):ℝ)⁻¹ •
      ((width (M i):ℝ) • y i - embed (rounded (M i) (y i)))) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) (tendsto_inv_atTop_zero.comp hm)
    rw [norm_smul_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (nearest_error _ _)
  have he (i : ι) : y i - (width (M i):ℝ)⁻¹ •
      ((width (M i):ℝ) • y i - embed (rounded (M i) (y i))) =
      Stair.point (M i) (rounded (M i) (y i)) := by
    rw [smul_sub,inv_smul_smul₀ (Nat.cast_pos.mpr (width_pos _)).ne',sub_sub_cancel]
    rfl
  have hu := ((hx.const_smul (s/r)).sub ht).const_smul r
  rw [sub_zero,smul_smul,mul_div_cancel₀ _ hr.ne'] at hu
  exact hu.congr fun i => congrArg (r • ·) (he i)

theorem Size.location_eq (b : Size F r j n) (hm : 8 ≤ m) {x : Point 2}
    (hx : QFTInfra.Foundation.radius x < 1/2) :
    location r (scale F j).val m x = bend r (scale F j).val m x := by
  have hr := b.positive
  have hs := (scale F j).property
  have hu : (scale F j).val / r ≤ 1/4 :=
    (div_le_iff₀ hr).mpr (by linarith only [b.inner])
  have hv : ‖((scale F j).val/r) • x‖ ≤ 1/8 := by
    rw [norm_smul_of_nonneg ((div_pos hs hr).le)]
    exact (mul_le_mul hu ((Current.Multiple.norm_le_radius x).trans hx.le)
      (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  rw [location,picked,node,dite_eq_left (rounded_inner hm hv)]
  rfl

theorem bend_table {Δ : ℝ} {T : Mobius.Table} {M : ι → ℕ}
    (hm : Tendsto (fun i => (width (M i):ℝ)) l atTop) (hr : 0 < r)
    {s : ℝ} (hs : s ∈ Set.Ioc (0:ℝ) 1) (hT : T ∈ Clean (Inner 0 1)) :
    Converges l (fun i => push (bend r s (M i)) (fun _ => s^Δ) T)
      (stretch Δ s T) (Inner 0 1) := by
  refine ((Converges.const hT).push (f := fun i => bend r s (M i)) (f₀ := (s • ·))
    (u := fun _ _ => s^Δ) (u₀ := fun _ => s^Δ) (fun _ _ _ hx =>
      ⟨bend_limit hm hx hr s,tendsto_const_nhds⟩) (smul_right_injective _ hs.1.ne').injOn).mono ?_
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨smul_ne_zero hs.1.ne' hx.1,?_⟩
  have hx' : QFTInfra.Foundation.radius x < 1 := by simpa only [sub_zero] using hx.2
  rw [sub_zero,Stress.Geometry.radius_smul hs.1.le]
  exact (mul_lt_mul_of_pos_left hx' hs.1).trans_le (by rw [mul_one]; exact hs.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
