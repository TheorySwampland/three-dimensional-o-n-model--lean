module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Menu

/-! Resolve every actual point and its distance against the very same ordered raw mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target

open Critical Network Network.Diagram Cut
open Magnetic.Word.Geometry (site unit loc scene Accurate Fine Allowed Ready)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Stress (position)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {s : Shape} {B L j : ℕ} {R τ : Spacing} {T A δ : ℝ} {X : Data s}
    {κ : Type} {F : Flow.Frame κ} {u : Atom s}

open Network.Flow.Mark (Book)
open Contact (Words marks)
open Survey (Index span)
open Real
variable {b : Book κ} {t : F.Tone} {w : Words t} {ε : ℝ}

open MeasureTheory NonGaussian Stress.Fixed
open Equator.Rigid (axialUnit)
open StatisticalMechanics (shift)
open scoped Topology
variable {ν : Collision.State} (hν : IsFreeBoundaryState betaChi ν)
    {m g H : ℕ}

open Reference
open Recovery.Letter
open Survey (thickness shell referenceMass)
open Stress.Fixed.Construction.WallGate.Door (predict)
open Chain.Scale.Report.Gain.Carrier (reader)
variable {A₀ : Type} [Fintype A₀] [MeasurableSpace A₀] [MeasurableSingletonClass A₀]
    {K : Channel (width m) (A₀ × Tag.Bits)}
    {P : Recovery.Letter.Sensor (A₀ × Tag.Bits) 0 L}
    {U C c D z : ℝ}
local notation "H₀" => thickness 4 j
local notation "Y₀" => shell m g H₀
local notation "W" => Contact.marks b t j w
local notation "O" => Reference.Sensor.draw (reader P) ν
local notation "u₀" => referenceMass (K := K) (g := g) (H := H₀) Tag.mark W O

set_option maxHeartbeats 650000 in
theorem item (hτ : b.unit.val ≤ 1) (hw : Ready ε t j w)
    (hB : F.ratio.val = (B:ℝ))
    (ha : (spacing T).val * width L = (Signal.step F j).val)
    (hr : ∀ u ∈ w, Accurate R T δ B (scene t) u)
    (he : δ * F.period ≤ (Signal.step F j).val) (hd : 0 ≤ δ)
    (h : Magnet.Menu hν K P g j W U D c) (i : Index W) :
    let a := (W).get i
    let n := span m g H₀ a L
    let x := sample hν b R T B L j w i
    0 < u₀ i ∧ (√(u₀ i))⁻¹ ≤ exp (D*j) ∧
      Cube.Good n (predict n x) U ∧
      Cube.Good n ((√(u₀ i))⁻¹ • predict n (Tag.average P a.2.2) - predict n x)
        (U*exp (-c*j)) := by
  intro a n x
  let v := atom w i
  let q := Short.mesh R b.unit T B (scene t) v
  have hl : unit B (scene t) v ≤ F.period := by
    rw [← hB]
    exact (hw.units _ (atom_mem i)).2
  have hc := (mul_le_mul_of_nonneg_left hl hd).trans he
  have ht := hr v (atom_mem i)
  have hs := at_index hw i
  have hh : a.1 = Collision.cell (Signal.step F j) (Signal.place B (scene t) v) := by
    rw [← hB]
    exact congrArg Prod.fst hs
  have hu : a.2.1 = ⌊Short.size b.unit B (scene t) v / (Signal.step F j).val⌋₊ := by
    rw [← hB]
    exact congrArg (fun y => y.2.1) hs
  have hv : a.2.2 = Magnetic.Word.Geometry.color (scene t) v := congrArg (fun y => y.2.2) hs
  have hq : |q.val⁻¹ / width L - (a.2.1:ℝ)| ≤ 1 := by
    rw [hu]
    exact ratio_error hτ ht hc ha
  have hy : offset R T B (scene t) v L a.1 ∈ box (10*width L) := by
    rw [hh,mem_box_norm,Nat.cast_mul,Nat.cast_ofNat]
    exact offset_bound ha ht hc
  obtain ⟨h₁,h₂,h₃⟩ := h i q hq
  refine ⟨h₁,h₂,?_⟩
  rw [hv]
  exact h₃ _ hy _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target
end
