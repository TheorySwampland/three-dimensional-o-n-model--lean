module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pressure.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Screen
import Mathlib.Tactic.Linarith

/-! Curvature pressure at the physical rates on the common screened neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (CompactSource PositiveSource Pricing Rate)
open Price (Paid Hole)
open Source.Expansion (Schedule affine Series)
open scoped Classical

variable {F : Frame} {B C D K M H L U X₀ A a u v d q b r l γ t ε : ℝ}
    {f g ω : Point 2 → ℝ} {x y : Point 2} {z : Site} {P : Pricing F.ν B}
    {Y X : Observable} {I : Finset Site}
open Source.Expansion (Segment)
open Single.Pressure (Small Power)
open Source (quadratic quadratic_nonneg)
open Equator.Quiet.Profile.Insertion (cut_mem cut_compact cut_one cut_zero cut_smooth)
open Source.Motion (quadratic_norm)
open Optics (Constants)
variable {R T j e σ : ℝ}
variable {w : Window}
variable {η J : ℝ}
open Single (Station reach fixed singleCost Regular)
variable {s : Schedule F.ν B} {n m k : ℕ} {Z E : ℝ} {v₀ : Point 2 → ℝ}
open Source.Strong (Placement)
open Source.Cloud (leg)
open StatisticalMechanics
variable {τ : ℝ}
variable {n₀ n₁ : ℕ} {X₁ : ℝ}
open Delay.Central (Floor Well)
variable {o : Scene hν hS hp} {R₀ : ℝ}
open Single (Model)
open Peak (Sample)
variable {r₀ : Rates}

theorem pressure (h : Well o 4096) : Seam.Pressure o := by
  obtain ⟨b,hb,hf⟩ := Delay.Central.floor hν
  obtain ⟨δ,hδ,L,hL,hs⟩ := h.screens hb
  refine ⟨min δ (1/8),⟨lt_min hδ.1 (by norm_num),(min_le_left ..).trans hδ.2⟩,
    L,hL,fun r hr => ?_⟩
  have hc := Scene.relax hr (min_le_right ..) hL
  filter_upwards [hs r (Scene.relax hr (min_le_left ..) le_rfl),
    Ioo_mem_nhdsGT (half_pos hc.field.1)] with γ hg he
  obtain ⟨C,hC,R₀,h₀,hcov⟩ := hg
  exact assemble hc he.1 (by linarith only [he.2]) hC h₀ hcov hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure
end
