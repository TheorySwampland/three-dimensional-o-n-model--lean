module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Valid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Map

/-! Tested transport of a local sine packet is enough to
identify all readings of its spherical image. This uses no
density assertion for atomic measures in total variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open QFTInfra.Foundation (Point radius)
open Atlas (Space)
open MeasureTheory Set Metric
open scoped ENNReal

namespace Footprint

open Network Network.Flow Letter.Period.Magnetic
open Critical (Spacing)
open Registration
open Registration.Arm (Anchor)
open Mixed (Graph)

variable {κ : Type} {F F' : Frame κ} {u s K C ε : ℝ}
    {v : Space} {ρ a : Spacing} {M : Model F}

variable {l δ : ℝ} {η : Wide}

structure Mount (M : Model F) (F' : Frame κ) (u s : ℝ) (a : Spacing)
    (C ε l : ℝ) (ρ : Spacing) : Prop where
  narrow : Narrow M F' s a
  price : Price M F' C ε
  cube : u < 1/2
  chart : ρ.val ≤ 1/4
  positive : 0 ≤ l
  width : l ≤ 1/8
  deep : 16*l ≤ ρ.val
  lattice : ∃ j : ℤ, ρ.val = F.period^j
  room : ρ.val/8 ≤ M.radius*l

def Reads (M : Model F) (h : Anchor v) (ρ : Spacing) (η : Wide)
    (s : ℝ) (a : Spacing) (l δ : ℝ)
    (x : Slot.Mass F' u) (Y : N Graph) : Prop :=
  ∀ L : Table.Map (Slot.Local F' u), ∀ T : Table.Map Graph,
    (∀ w : Slot.Local F' u, Plain w.val →
      N.eval _ (Slot.point η w) L =
        N.eval _ (((s/a.val)^δ)^w.val.1 •
          M.raw l (realize h ρ (Micro.shrink s a w.val))) T) →
    N.eval _ x L = N.eval _ Y T

namespace Mount

variable (e : Mount M F' u s a C ε l ρ)

def offer (z : Anchor v) : Slot.Mass F' u →L[ℝ] N Graph :=
  send z u l ρ e.price

theorem contract (z : Anchor v) : ‖e.offer z‖ ≤ 1 := send_bound z e.price

theorem copy (z : Anchor v) (hp : 0 ≤ F'.protect) (hs : s ≤ 1)
    (ha : a.val ≤ s) (ht : ∃ j : ℤ, a.val = F'.period^j)
    (w : Slot.Local F' u) (hw : Plain w.val) :
    e.offer z (Micro.copy C ε (Micro.small hp w hs a ha ht hw)) =
      M.raw l (realize z ρ (Micro.shrink s a w.val)) :=
  send_atom z e.price _ (e.price.bound z e.chart e.positive e.width e.deep
    (e.narrow.bounded w e.cube) (Micro.plain s a w.val))

variable {x y : Slot.Mass F' u}
    {hp : 0 ≤ F'.protect} {hs : s ≤ 1} {ha : a.val ≤ s} {ht : ∃ j : ℤ, a.val = F'.period^j}
    (hy : Micro.Paired η hp hs a ha ht C ε δ x y)

include hy in
theorem reads (z : Anchor v) :
    Reads M z ρ η s a l δ x (e.offer z y) := by
  intro L T h
  obtain ⟨R,hR⟩ := send_test (u := u) (s := l) (ρ := ρ) z e.price T
  change N.eval _ x L = N.eval _ (send z u l ρ e.price y) T
  rw [hR]
  refine hy L R fun w hw => ?_
  rw [← hR,map_smul]
  change _ = N.eval _ (_ • e.offer z _) T
  rw [e.copy z hp hs ha ht w hw]
  exact h w hw

end Mount

end Footprint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
