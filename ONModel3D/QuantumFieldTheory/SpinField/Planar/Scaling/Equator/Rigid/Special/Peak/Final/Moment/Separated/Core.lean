module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Separated.Invariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Kernel.Target
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Kernel.Joint.Translate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Place the reduced source in the third prediction box. Its mass after translation is exactly the mass of the actual truncated source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated

open Filter Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Tail
open Price (Hole Paid)

variable {F : Frame} {X Y : Observable} {f g : Point 2 → ℝ}
    {z j : Site} {A B C D J K L M P R k u v w : ℝ}
open Stress.Fixed.Construction
open Gap.Infinity (reduced)
open Source.Tail.Outer (hole index)
variable {r : ℝ} {ν : Mesh.Grid.Law}
variable {a p α δ t E T U V H : ℝ}
open Asymmetric (vacuum)
open Source.Expansion renaming raw → rawValue

structure Core (F : Frame) (z j : Site) (f : Point 2 → ℝ) (A B C D J K r p : ℝ) : Prop where
  layout : Layout F z j r
  sparse : Sparse F j A B D f
  reference : Kernel.Target F.ν B p J K C
  ratio : 10^6 ≤ J
  far : A ≤ r/J
  charge : 1 ≤ K
  length : K ≤ exp F.t
  level : K*A^C ≤ r
  order : 1 ≤ C
  gain : 1 < p

namespace Core

variable (h : Core F z j f A B C D J K r p)
include h

theorem room : Center.Window F (r/J) :=
  ⟨h.layout.time,h.sparse.amp.trans h.far,h.layout.smooth⟩

theorem wall : Center.screen F (r/J) ≤ Count.inner (exp F.t) r := by
  have hu := div_le_div_of_nonneg_left (zero_le_one.trans h.layout.one)
    (by norm_num : (0:ℝ) < 10^6) h.ratio
  apply (Nat.cast_le (α := ℝ)).mp
  linarith only [h.room.screen_range.2,h.layout.outer.inner.2.2,
    mul_le_mul_of_nonneg_right hu (exp_pos F.t).le,h.layout.outer.large]

theorem mass : F.mass (F.removed (r/J) j f) ≤ F.mass f :=
  Frame.mass_mono h.sparse.free h.sparse.smooth.1
    (h.sparse.source.toCompactSource.removed F _ _) h.sparse.source.toCompactSource
    (h.sparse.source.removed F _ _).nonneg
    (fun y => mul_le_of_le_one_right (h.sparse.source.nonneg y) (Insertion.cut_mem _ _).2)

theorem estimate (hc : Gap.Compact.ProductControl F.ν T) (ht : 0 < T)
    (hp : Holes F z (hole r) P) (hs : IsScalarProbe F.A) :
    let g := F.removed (r/J) j f
    |rawValue F g (pair F z) - vacuum F z * F.mass g| ≤
      T^3 * (P^2 * (K*A^C*r^(-p)*F.mass f)) := by
  let f' := Kernel.Joint.pull F j f
  have hf : PositiveSource f' B := Kernel.Joint.source h.sparse.source F j
  have ha : Band.Thin A f' := by
    intro y
    simpa only [f',Kernel.Joint.pull,add_sub_cancel_right] using h.sparse.thin (y+F.position j)
  have hρ := h.sparse.smooth.1
  have hu := hf.removed F (r/J) 0
  have hb := Frame.covered_weight hρ hu.toCompactSource
  have hi := Gap.Infinity.reduced_support F.ν
    (dependsOn_box_mono ((Nat.sub_le _ 1).trans h.wall)
      ((h.room.compact f').weight_support hρ hu.integrable))
  have hh := h.reference F rfl h.layout.smooth h.length _ hf A h.sparse.amp ha r h.level
  have hg : F.mass (F.removed (r/J) 0 f') = F.mass (F.removed (r/J) j f) := by
    rw [Frame.mass,Frame.mass,Kernel.Joint.move_weight F j]
    exact (Displacement.shift_mean h.sparse.free hb.1 j).symm
  have hK := zero_lt_one.trans_le h.charge
  have hr := zero_lt_one.trans_le h.layout.one
  have hA := zero_lt_one.trans_le h.sparse.amp
  have hw := Frame.covered_weight hρ (h.sparse.source.toCompactSource.removed F (r/J) j)
  dsimp only
  rw [pairing h.sparse.free hs hw,Kernel.Joint.move_weight,Kernel.Joint.move_reduced h.sparse.free hb]
  exact h.layout.triple hc ht hp (Gap.Infinity.reduced_bounded F.ν hb) hi
    (hh.trans (mul_le_mul_of_nonneg_left (hg.le.trans h.mass) (by positivity)))

end Core

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated
end
