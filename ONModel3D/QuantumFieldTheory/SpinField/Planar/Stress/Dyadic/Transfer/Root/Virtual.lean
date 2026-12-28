module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Pure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance.Survey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Translate

/-! A single report net as a fixed configuration of the marked plan.
The phase places its central report at the actual cell offset. The
height argument remains free, and the unused color has no effect. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open StatisticalMechanics.PhaseDiagram

variable (N : Nets)

def virtual (b : Bool) (x : Point 2) (g : SpinGroup 3) : Sample :=
  let z := (N.frame g b).symm (offset x)
  let v : Height.Ordered := ((z, 0), 0)
  (g, v, v)

def slice (b : Bool) (L : ℝ) : Finset Label :=
  (Grid.Net.cells N.k L).map (tag b)

def index (b : Bool) (L : ℝ) : Grid.Net.Index N.k L ≃ ↥(N.slice b L) :=
  Finset.equivMap (tag b) (Grid.Net.cells N.k L)

theorem index_val (b : Bool) (L : ℝ) (i : Grid.Net.Index N.k L) :
    (N.index b L i).val = (b,i.val) := rfl

theorem virtual_origin (b : Bool) (x : Point 2) (g : SpinGroup 3) :
    N.point (N.virtual b x g) (b,0) = offset x := by
  have he : (side (N.virtual b x g) b).1.1 = (N.frame g b).symm (offset x) := by
    cases b <;> rfl
  change (N.frame g b) ((side (N.virtual b x g) b).1.1 + embed 0) = _
  rw [he, map_zero, add_zero, LinearEquiv.apply_symm_apply]

theorem virtual_anchor (b : Bool) (x : Point 2) (g : SpinGroup 3) :
    N.anchor (N.virtual b x g) (b,0) = 0 := by
  rw [anchor, N.virtual_origin, nearest_zero_iff]
  exact offset_mem x

theorem virtual_point (b : Bool) (x : Point 2) (g : SpinGroup 3) (i : Site) :
    N.point (N.virtual b x g) (b,i) = Grid.Net.center N.k (N.length b) x g i := by
  have ht := N.point_localTag (N.virtual b x g) (b,0) i
  have he : localTag (b,0) i = (b,i) := Prod.ext rfl (zero_add i)
  rw [he, N.virtual_origin] at ht
  rw [Grid.Net.center, add_comm]
  exact sub_eq_iff_eq_add.mp ht

variable (W : Grid.Window) (ν : Grid.Law) (b : Bool) (x : Point 2) (g : SpinGroup 3)
    {L : ℝ} {r : ℕ}

theorem fixed_channel_of_le (hL : 1 ≤ L) (hr : Grid.Net.reach (N.length b) L ≤ r)
    (i : Grid.Net.Index N.k L) (u : ℝ) (a : Option Posterior.Axis) (j : Fin 2) :
    W.channel ν (Grid.Net.reach (N.length b) L) N.k (N.length b) g u
      (Grid.Net.center N.k (N.length b) x g i) a j =
    W.channel ν r N.k (N.length b) g u
      (Grid.Net.center N.k (N.length b) x g i) a j := by
  have hu (v : Site) := Grid.Net.weight_mem W ν N.hk (N.length_four b) hL x g i u a (v := v)
  funext σ
  rw [W.channel_eq_tsum (fun v hv => hu v hv),
    W.channel_eq_tsum (fun v hv => Cut.box_subset hr (hu v hv))]

theorem fixed_signal_of_le (hL : 1 ≤ L) (hr : Grid.Net.reach (N.length b) L ≤ r)
    (η : Height.Label) (i : Grid.Net.Index N.k L) (a : Fin 2) :
    (N.fixed W ν b L x g η).signal (i,a) =
      (N.family W ν r (N.virtual b x g) (b,0) b (N.slice b L)).signal
        (Height.level N.k N.D η) (N.index b L i,a) := by
  simp only [family, N.index_val, varying, ↓reduceIte, N.virtual_point]
  exact N.fixed_channel_of_le W ν b x g hL hr i (Height.level N.k N.D η i) none a

theorem fixed_velocity_of_le (hL : 1 ≤ L) (hr : Grid.Net.reach (N.length b) L ≤ r)
    (η : Height.Label) (i : Grid.Net.Index N.k L) (d : Posterior.Axis) (a : Fin 2) :
    (N.fixed W ν b L x g η).velocity i d a =
      (N.family W ν r (N.virtual b x g) (b,0) b (N.slice b L)).velocity
        (Height.level N.k N.D η) (N.index b L i) d a := by
  have hu : N.factor (b,0) (b,i.val) d = 1 := N.factor_same rfl _
  simp only [family, N.index_val, varying, ↓reduceIte, N.virtual_point, hu, one_smul]
  exact N.fixed_channel_of_le W ν b x g hL hr i (Height.level N.k N.D η i) (some d) a

theorem reach_le (h : L ≤ N.depth b) : Grid.Net.reach (N.length b) L ≤ N.reach := by
  rw [← N.reach_eq b]
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_left h
    (mul_nonneg (by norm_num) (N.length_pos b).le))

theorem fixed_signal (hL : 1 ≤ L) (hr : L ≤ N.depth b)
    (η : Height.Label) (i : Grid.Net.Index N.k L) (a : Fin 2) :
    (N.fixed W ν b L x g η).signal (i,a) =
      (N.family W ν N.reach (N.virtual b x g) (b,0) b (N.slice b L)).signal
        (Height.level N.k N.D η) (N.index b L i,a) :=
  N.fixed_signal_of_le W ν b x g hL (N.reach_le b hr) η i a

theorem fixed_velocity (hL : 1 ≤ L) (hr : L ≤ N.depth b)
    (η : Height.Label) (i : Grid.Net.Index N.k L) (d : Posterior.Axis) (a : Fin 2) :
    (N.fixed W ν b L x g η).velocity i d a =
      (N.family W ν N.reach (N.virtual b x g) (b,0) b (N.slice b L)).velocity
        (Height.level N.k N.D η) (N.index b L i) d a :=
  N.fixed_velocity_of_le W ν b x g hL (N.reach_le b hr) η i d a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
