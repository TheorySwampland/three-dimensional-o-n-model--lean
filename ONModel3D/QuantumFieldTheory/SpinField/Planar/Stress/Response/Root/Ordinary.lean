module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Public
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Translate

/-! A finite ordinary measurement table at its physical positions.
The spin box at each center is large enough to include the entire
sampled window. No observation has been clipped. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Mesh.Root (Nets)
open StatisticalMechanics.PhaseDiagram
open Scaling


variable {ν : Grid.Law} {h : ℝ}

def extent (ℓ : ℝ) (p : Point 2) : ℕ := ⌈‖p‖ + ℓ / 2⌉₊

theorem extent_covers (W : Grid.Window) (ν : Grid.Law)
    {k ℓ : ℝ} (hk : 4 ≤ k) (hℓ : 4 ≤ ℓ) (g : SpinGroup 3) (a : ℝ)
    (p : Point 2) (b : Option Posterior.Axis) (i : Site)
    (hi : W.weight ν k ℓ g a p b i ≠ 0) : i ∈ box (extent ℓ p) := by
  rw [mem_box_norm, ← Grid.norm_embed]
  refine (norm_le_norm_sub_add _ p).trans (le_trans ?_ (Nat.le_ceil _))
  rw [add_comm]
  exact add_le_add le_rfl (W.weight_support hk hℓ hi)

def channel (N : Nets) (b : Bool) (w : Nets.Sample) (W : Grid.Window) (ν : Grid.Law)
    (i : Site) (d : Option Posterior.Axis) (j : Fin 2) : Observable :=
  let p := N.point w (b,i)
  W.channel ν (extent (N.length b) p) N.k (N.length b) w.1 (N.height w (b,i)) p d j

def ordinary (N : Nets) (b : Bool) (w : Nets.Sample) (W : Grid.Window) (ν : Grid.Law)
    (n : ℕ) (h L : ℝ) : Grid.Table (Grid.Net.Index N.k L) where
  root := Grid.Net.origin N.k L
  pos i := (mesh n).val • N.point w (b,i.val)
  signal i := channel N b w W ν i.1 none i.2
  velocity i d j := Chain.cost h⁻¹ d • channel N b w W ν i (some d) j

theorem channel_controlled (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (N : Nets) (b : Bool) (w : Nets.Sample)
    (i : Site) (d : Option Posterior.Axis) (j : Fin 2) :
    Posterior.Controlled ν (Signal.rate (Grid.Net.variancePrice W N.k))
      (max 2 (Grid.Net.variancePrice W N.k)) (channel N b w W ν i d j) :=
  W.controlled_channel hν N.hk (N.length_four b)
    (Height.level_mem N.k N.D (Nets.side w b).1.2 i).2 (Or.inl rfl) w.1
    (N.point w (b,i)) d j

theorem ordinary_moment (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (N : Nets) (b : Bool) (w : Nets.Sample)
    (n : ℕ) (h L : ℝ) :
    Probe.FiniteMoment ν (ordinary N b w W ν n h L) := by
  have hB : 1 ≤ max 2 (Grid.Net.variancePrice W N.k) :=
    (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)
  have hi (i d j) := (channel_controlled hν W N b w i d j).window (Signal.rate_pos _) hB
  constructor
  · exact fun i => hi i.1 none i.2
  · exact fun i d j => (Posterior.Window.const ν (Chain.cost h⁻¹ d)).mul (hi i (some d) j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
