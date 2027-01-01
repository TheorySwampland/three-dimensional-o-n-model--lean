module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Clean
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The successive arm tests vary continuously even if the
input word has a point at the coordinate center. Each first
dilation fits the smaller cutoff ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Critical Network Network.Flow
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open QFTInfra.Foundation (Point)
open Network.Flow.Slot (Local Line point)
open Calibration.High
open scoped Ring

namespace Coordinate

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val
local notation "W" => Table.Map X.F.Tone

open Equator.Rigid (normalizedKernel)
open Acceleration.Graph (program program_succ unitStep listing)
open Network.Mobius (Ball Outer)
open Network.Mobius.Table (Converges Kit zoom stretch zoom_zero symmetric)
local notation "K" => normalizedKernel Q
local notation "r₀" => Network.Mobius.Table.unit

variable {I : Type} {l : Filter I} {T : I → Network.Mobius.Table} {t : Network.Mobius.Table}

theorem contract (ht : Converges l T t (Ball 0 1)) :
    Converges l (fun i => unitStep X.F Δ (T i)) (unitStep X.F Δ t) (Ball 0 r₀) := by
  have hp : 0 < B⁻¹ := inv_pos.mpr X.F.ratio.property
  have he := ht.zoom (tendsto_const_nhds (x := (0:Point 2)))
    (tendsto_const_nhds (x := B⁻¹)) (tendsto_const_nhds (x := Δ)) hp
  simp only [zoom_zero,zero_add] at he
  refine he.mono ?_
  rintro _ ⟨x,hx,rfl⟩
  change QFTInfra.Foundation.radius (x-0) < 1 at hx
  change QFTInfra.Foundation.radius (B⁻¹ • x - 0) < r₀
  rw [sub_zero,Stress.Geometry.radius_smul hp.le]
  rw [sub_zero] at hx
  refine (mul_lt_of_lt_one_right hp hx).trans_le ?_
  rw [Network.Mobius.Table.unit,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [X.h.fit.protect,X.h.fit.ratio])

theorem program_limit (ht : Converges l T t (Ball 0 1)) (n : ℕ) :
    Converges l (fun i => program K Δ X.k X.F n (T i))
      (program K Δ X.k X.F n t) (Ball 0 r₀) := by
  induction n with
  | zero => exact contract X ht
  | succ n ih =>
    have hk : Kit.Converges l (fun _ => X.k) X.k :=
      ⟨fun _ _ => tendsto_const_nhds,fun _ => rfl,fun _ => rfl,X.valid.small,X.valid.linear.outside⟩
    have hs := symmetric X.valid.geometry.conformal
    have hK : Network.Mobius.Table.Kernels l (fun _ => K) K :=
      fun n i y y₀ hy hh => (X.valid.geometry.continuous n i y₀ hy).tendsto.comp hh
    simp only [program_succ]
    refine contract X ((ih.cut (tendsto_const_nhds (x := Δ)) hk hK (fun _ => hs) hs).mono ?_)
    exact fun _ h => lt_of_lt_of_le h (by norm_num [Network.Mobius.Table.unit] : r₀ ≤ 1)

theorem read_limit (ht : Converges l T t (Ball 0 1)) (n : ℕ) :
    Tendsto (fun i => listing K Δ X.k (program K Δ X.k X.F n (T i))) l
      (𝓝 (listing K Δ X.k (program K Δ X.k X.F n t))) := by
  have hd : Disjoint (Outer 0 1) (Ball 0 r₀) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have : r₀ ≤ 1 := by norm_num [Network.Mobius.Table.unit]
    exact (lt_of_lt_of_le hy this).not_ge (le_of_lt hx)
  have hs := symmetric X.valid.geometry.conformal
  have hK : Network.Mobius.Table.Kernels l (fun _ => K) K :=
    fun n i y y₀ hy hh => (X.valid.geometry.continuous n i y₀ hy).tendsto.comp hh
  refine tendsto_pi_nhds.mpr fun i => ?_
  exact ((Converges.outer (tendsto_const_nhds (x := Δ)) (X.valid.linear.outside i)).mul
    (program_limit X ht n) hd).value hK (fun _ => hs) hs

end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
