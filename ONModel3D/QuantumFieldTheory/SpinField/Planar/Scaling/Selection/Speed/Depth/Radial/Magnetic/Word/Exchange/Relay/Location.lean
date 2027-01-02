module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Station.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Annulus.Access
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An arbitrary intermediate physical ring, without any thin inner report, supports the three calibration positions and a translated reference point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay

open Critical Filter Finset Real TreeJet WordJet PowerSeries Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (extentBox axis)
open Expense (StateSpace Position pointKernel)
open Entry (sample)
open Exchange.Station (Point Distance centered Offset)
open Exchange.Projection (Bounds Projected)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m j d k : ℕ}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {β : Group3 →* Equiv.Perm A} {Q : Model (StateSpace A m j)}
    {mark : Fin 2 → A → ℝ} {a b : Signal.Mark} {i : Fin 2}
    {q : Bounds k} {u v : Direction}
local notation "S" => box (extentBox m j)

structure Location (m j d : ℕ) (a b : Signal.Mark) : Prop where
  place : Position m j d b.1
  close : ‖b.1-width m • a.1‖ ≤ 2*(width m:ℝ)
  distance : Distance m d a.2.1 b.2.1
  size : b.2.1 ≤ width m * width m^j
  space : ‖b.1‖ + (b.2.1:ℝ) + 2*(width m:ℝ) ≤ Layout.smallBox m j

namespace Location

variable (z : Location m j d a b) (hc : Meet.Mixing.Interior K)

def actual : Point K j d :=
  ⟨b.1,a.1,z.close,z.place,Annulus.letter (a := a) hc z.place z.close⟩

def first : Point K j d :=
  centered (p := 0) hc ⟨z.place.room,z.place.upper,by rw [smul_zero,norm_zero]; positivity,
    z.place.large⟩

include z in
theorem size_axis : ‖width m • axis a.2.1‖ ≤ (b.2.1:ℝ) := by
  rw [Annulus.axis_mul,Magnet.norm_axis]
  exact_mod_cast z.distance.lower

def second : Point K j d :=
  centered (p := axis a.2.1) hc ⟨z.place.room,z.place.upper,z.size_axis.trans
    (by linarith only [z.space,norm_nonneg b.1,Nat.cast_nonneg (α := ℝ) (width m)]),
      z.place.large⟩

def third : Point K j d := by
  refine centered (p := axis a.2.1+axis a.2.1) hc ⟨z.place.room,z.place.upper,?_,z.place.large⟩
  rw [smul_add]
  refine (norm_add_le ..).trans ((add_le_add z.size_axis z.size_axis).trans ?_)
  have he := Nat.add_le_add z.size z.size
  rw [← Nat.add_mul _ _ (width m^j)] at he
  exact_mod_cast he.trans (Nat.mul_le_mul_right _ (by omega : width m+width m ≤ 1+9*width m))

def forward : Point K j d := by
  refine centered (p := a.1+axis a.2.1) hc ⟨z.place.room,z.place.upper,?_,z.place.large⟩
  rw [smul_add]
  have hv : ‖width m • a.1‖ ≤ 2*(width m:ℝ)+‖b.1‖ :=
    (norm_le_norm_sub_add _ b.1).trans (add_le_add (by rw [norm_sub_rev]; exact z.close) le_rfl)
  exact (norm_add_le ..).trans ((add_le_add hv z.size_axis).trans (by linarith only [z.space]))

end Location

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay
end
