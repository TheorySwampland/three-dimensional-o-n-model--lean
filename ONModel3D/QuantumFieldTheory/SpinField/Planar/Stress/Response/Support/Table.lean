module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Support.Footprint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Control

/-! Locality of every actual signal and velocity in the complete marked
design. The same support statement persists after normalizing velocity
units and restricting to any exact subtable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Support

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Mesh
open Mesh.Root (Nets Trim)


variable {I J : Type} {q : Bool} {N : Nets}
    {b : Spacing} {n : ℕ} {h L : ℝ} {T : Grid.Table I} {U : Grid.Table J}
    {e : J ↪ I}

structure Inside (T : Grid.Table I) (b : Spacing) (h : ℝ) : Prop where
  signal : ∀ i c, DependsOn (T.signal (i,c)) (patch b (T.pos i) (8*h) : Set Site)
  velocity : ∀ i d c, DependsOn (T.velocity i d c) (patch b (T.pos i) (8*h) : Set Site)

theorem Inside.normal (ht : Inside T b h) : Inside (Probe.normal T h) b h :=
  ⟨ht.signal, fun i d c _ _ he => congrArg (Chain.cost h d * ·) (ht.velocity i d c he)⟩

theorem Inside.reroot (ht : Inside T b h) (i : I) : Inside {T with root := i} b h :=
  ⟨ht.signal, ht.velocity⟩

theorem Inside.trim (ht : Inside T b h) (he : Trim T U e L) : Inside U b h := by
  constructor
  · intro i c
    rw [he.signal, he.pos]
    exact ht.signal _ _
  · intro i d c
    rw [he.velocity, he.pos]
    exact ht.velocity _ _ _

theorem channel (ν : Grid.Law) (W : Grid.Window)
    (hn : 0 < n) (hh : 0 < h) (hℓ : N.length q = n*h) (w : Nets.Sample)
    (i : Site) (d : Option Posterior.Axis) (j : Fin 2) :
    DependsOn (Root.channel N q w W ν i d j)
      (patch (mesh n) ((mesh n).val • N.point w (q,i)) (8*h) : Set Site) := by
  intro σ τ he
  unfold Root.channel Grid.Window.channel Signal.field
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ patch (mesh n) ((mesh n).val • N.point w (q,i)) (8*h)
  · rw [he x hx]
  have hz : W.weight ν N.k (N.length q) w.1 (N.height w (q,i)) (N.point w (q,i)) d x = 0 := by
    by_contra hw
    apply hx
    apply mem_patch.mpr
    change ‖(mesh n).val • Grid.embed x - _‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (mesh n).property.le]
    refine (mul_le_mul_of_nonneg_left (W.weight_support N.hk (N.length_four q) hw)
      (mesh n).property.le).trans ?_
    rw [← mul_div_assoc, Root.length_physical hn hℓ]
    linarith
  rw [hz, zero_mul, zero_mul]

theorem ordinary (ν : Grid.Law) (W : Grid.Window)
    (hn : 0 < n) (hh : 0 < h) (hℓ : N.length q = n*h) (w : Nets.Sample) (L : ℝ) :
    Inside (Root.ordinary N q w W ν n h L) (mesh n) h :=
  ⟨fun i c => channel ν W hn hh hℓ w i none c,
    fun i d c _ _ he => congrArg (Chain.cost h⁻¹ d * ·)
      (channel ν W hn hh hℓ w i (some d) c he)⟩

theorem Inside.extend (ht : Inside T b h) (z : Spacing → Spacing) (hh : 0 < h)
    (hb : b.val ≤ h) (c : ℝ) (x y : Point 2) :
    Inside (Probe.extend T z b h c x y) b h := by
  constructor
  · rintro (i|i) j
    · exact ht.signal i j
    simp only [Probe.extend, Sum.elim_inr]
    split
    · exact fun _ _ he => congrArg (c * ·) (signal_depends z _ hh hb he)
    · exact fun _ _ _ => rfl
  · rintro (i|i) d j
    · exact ht.velocity i d j
    simp only [Probe.extend, Sum.elim_inr]
    split
    · exact fun _ _ he => congrArg (c * ·) (moving_depends z _ hh hb d he)
    · exact fun _ _ _ => rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Support
end
