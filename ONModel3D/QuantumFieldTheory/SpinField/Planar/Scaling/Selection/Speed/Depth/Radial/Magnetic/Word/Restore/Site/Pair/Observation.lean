module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Chart
import Mathlib.Tactic.FinCases

/-! The survey reference pair is exactly the product of the two field
readings at zero and the specified lattice displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Reference MeasureTheory Filter
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Recovery.Letter
open Recovery.Strong.Magnetic (info info_le)
open Letter.Packet.Field.Annulus (band within beyond)
open Letter.Packet.Field.Plane.Vertex (affine)
open Chain.Scale.Report.Gain.Joining
open Meet.Marker (Second)
open scoped Topology Classical

variable {A : Type} [Fintype A] {μ : FieldLaw 2}
    {W : Reader (A × Recovery.Letter.Tag.Bits)} {δ C : ℝ}
    {x y : Point 2} {r : Spacing} {i : Fin 2} {R : ℝ}


open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law Reads)
open Meet.Mixing.Private (observe array)
open Survey (axis sites shell included support)
open Finset
open Stress.Insertion.Radial (axisTime radius_axisTime)
open Stress.Geometry (radius_smul)
open QFTInfra.Foundation (radius)

theorem axis_length (n : ℕ) : radius (embed (axis n)) = n := by
  have he : embed (axis n) = (n:ℝ) • axisTime := by
    funext j
    change ((axis n j : ℤ) : ℝ) = (n:ℝ) * (Pi.single 0 (1:ℝ) : Point 2) j
    fin_cases j <;> simp [axis]
  rw [he,radius_smul (Nat.cast_nonneg _),radius_axisTime,mul_one]

theorem axis_ne {n : ℕ} (hn : 0 < n) : (0 : Site) ≠ axis n := by
  intro h
  have ht := congrFun h 0
  simp [axis] at ht
  omega

theorem one_coordinate {I B : Type} [Fintype I] [DecidableEq I] [Fintype B]
    (p : I → Law B) (i : I) (d : B → ℝ) :
    (Law.array p).mean (fun z => d (z i)) = (p i).mean d := by
  let f := fun j : I => if j = i then d else fun _ : B => (1:ℝ)
  have he (z : I → B) : d (z i) = ∏ j, f j (z j) := by
    rw [Fintype.prod_eq_single i (fun j h => by simp [f,h]),show f i = d from ite_eq_left rfl]
  refine (congrArg (Law.array p).mean (funext he)).trans ?_
  rw [Law.array_factor,Fintype.prod_eq_single i (fun j h => by simp [f,h])]
  simp [f]

theorem two_coordinates {I B : Type} [Fintype I] [DecidableEq I] [Fintype B]
    (p : I → Law B) (i j : I) (h : i ≠ j) (d : B → ℝ) :
    (Law.array p).mean (fun z => d (z i) * d (z j)) = (p i).mean d * (p j).mean d := by
  have h₁ : Reads ({j}ᶜ) (fun z : I → B => d (z i)) :=
    fun _ _ he => congrArg d (he i (by simp [h]))
  have h₂ : Reads {j} (fun z : I → B => d (z j)) :=
    fun _ _ he => congrArg d (he j (by simp))
  exact (Law.array_disjoint h₁ h₂ disjoint_compl_left p).trans
    (congrArg₂ (· * ·) (one_coordinate p i d) (one_coordinate p j d))

def rawPair (μ : FieldLaw 2) (W : Reader (A × Tag.Bits)) (δ : ℝ) (n : ℕ) :=
  ∫ ω, motif W δ (embed 0) unit 0 ω * motif W δ (embed (axis n)) unit 0 ω ∂μ.toMeasure

variable [MeasurableSpace A] [MeasurableSingletonClass A] {g m H : ℕ}

set_option maxHeartbeats 1200000 in
theorem observed_pair (μ : FieldLaw 2) (W : Reader (A × Tag.Bits)) (δ : ℝ)
    (K : Channel (width m) (A × Tag.Bits)) (g H : ℕ)
    (w : List Signal.Mark) (j : Survey.Index w) (hn : 0 < (w.get j).2.1) :
    Survey.referenceMass (K := K) (g := g) (H := H) Tag.mark w (W.sensor.draw μ) j =
      rawPair μ W δ (w.get j).2.1 := by
  let Y := shell m g H
  let V := sites K Y w
  let u : ↥V := ⟨0,included K Y w j (by simp [Survey.support])⟩
  let v : ↥V := ⟨axis (w.get j).2.1,included K Y w j (by simp [Survey.support])⟩
  have hne : u ≠ v := fun he => axis_ne hn (congrArg Subtype.val he)
  rw [Survey.referenceMass,← Meet.Mixing.Private.integral,rawPair]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  have h := two_coordinates (fun i : ↥V => W.sensor.read ω i.val) u v hne (Tag.mark 0)
  refine h.trans ?_
  exact congrArg₂ (· * ·) (congrFun (motif_unit W δ (0,0,0)) ω).symm
    (congrFun (motif_unit W δ (axis (w.get j).2.1,0,0)) ω).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
