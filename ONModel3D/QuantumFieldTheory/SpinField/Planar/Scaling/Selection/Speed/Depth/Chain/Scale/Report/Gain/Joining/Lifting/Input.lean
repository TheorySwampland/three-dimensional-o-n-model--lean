module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Enlarge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Neighborhood
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Continuous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Family

/-! The local estimates on the seed and on the null space do
not use a choice of dynamics on the finite coordinate space.
We can therefore insert the measured prediction afterwards. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting

open Finset Filter MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Tier (Slim Symmetric Respects lo)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m n r k j a i t : ℕ} {p : Letters A} {β : Group3 →* Equiv.Perm A}
    {K : Channel (width m) A} {V W X Y Z : Hilbert p} {d D c C b B e E : ℝ}


open Spectrum (Base Band Admitted Damping)
variable {x : Base β K p} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α P R H : ℝ} {z : F}

open Carrier.Contact (Words Follows)
open Speed.Depth.Radial.Magnetic.Actual.Pin (op_limit)

namespace Frame

variable {f : Frame x F} {N : ℕ} {u : f.Coordinates a N C} {M : F →L[ℝ] F}

structure Input (f : Frame x F) (k a N : ℕ) (c C d e : ℝ) where
  coordinate : f.Coordinates a N C
  crude : f.Crude (4*k) c C e
  high_two : coordinate.Kernel 2 d
  high : coordinate.Kernel k d

def refit (f : Frame x F) (D : F ≃ₗ[ℝ] F) : Frame x F := ⟨f.seed,D⟩

def Coordinates.refit (w : f.Coordinates a N C) (D : F ≃ₗ[ℝ] F) :
    (f.refit D).Coordinates a N C where
  read := w.read
  same := w.same
  cost := w.cost
  support := w.support
  admitted := w.admitted
  right := w.right

def Input.refit (w : f.Input k a N c C d e) (D : F ≃ₗ[ℝ] F) :
    (f.refit D).Input k a N c C d e where
  coordinate := w.coordinate.refit D
  crude := w.crude
  high_two := w.high_two
  high := w.high

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {L : F ≃ₗ[ℝ] G}

def Input.data (w : f.Input k a N c C d e) (ht : w.coordinate.Updates)
    (h : Change.Chart L B) (hr : Change.Rate L f.shift (d/2/2))
    (hF : ∀ z, ‖f.shift z‖ ≤ P*‖z‖) (hC : C ≤ R) (hR : 0 ≤ R)
    (hB : B^2 ≤ R) (hP : P ≤ R) : f.Data k a N c R d e where
  coordinate := enlarge w.coordinate le_rfl hC hR
  dynamics := ht
  inverse := fun n z => (h.iterate hr n z).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le) (norm_nonneg _))
  advance := fun z => (hF z).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
  crude := increase hC w.crude
  high_two := enlarged_kernel (w := w.coordinate) le_rfl hC hR le_rfl hC w.high_two
  high := enlarged_kernel (w := w.coordinate) le_rfl hC hR le_rfl hC w.high

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting
end
