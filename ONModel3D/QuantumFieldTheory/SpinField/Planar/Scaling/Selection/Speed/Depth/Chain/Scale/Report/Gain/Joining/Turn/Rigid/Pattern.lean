module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Cast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Push

/-! Separate the two types of physical endpoints. Distinct indices of the same low template remain distinct summands, with an identical geometric label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Calibration.Symmetry
open Scaling.Selection.Letter.Period.Magnetic
open scoped Classical
variable {κ : Type} {F : Frame κ} {w v : Flow.Family} {q : Flow.Sphere}
    {n m k : ℕ} {A B : ℝ}
open Network.Flow.Room (tag socket)
open Acceleration.Start
open Contact (End move sign coefficient)
open Mark.Tree (nodes_join)
open Recovery.Letter.Restart.Symmetry (site)
variable {G : Frame κ} {T : Tuning κ} {o : F.Tables} {ℓ : ℕ}
    {g : Group3} {x : Item} {i j : Contact.End G}
set_option maxHeartbeats 1200000
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {M : Motor F T ℓ o} {W : Flow.Family → ℝ} {E : G.ends = F.ends}

abbrev Target := Fin 2 ⊕ Finset Item

def label (G : Frame κ) : Contact.End G → Target
  | .inl c => .inl c
  | .inr i => .inr (nodes (G.lowWord i))

def turnLabel (g : Group3) : Target → Target
  | .inl c => .inl (g.2.perm c)
  | .inr i => .inr (i.image (Cube.item g))

def multiplier (G : Frame κ) (g : Group3) : Contact.End G → ℝ
  | .inl c => g.2.sign c
  | .inr i => polarity g.2 (G.lowWord i)

open Recovery.Letter.Restart.Symmetry (Signed)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem sign_square (g : Group3) (c : Fin 2) : g.2.sign c * g.2.sign c = 1 := by
  rw [← sq,Signed.sign_sq]

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem multiplier_square (G : Frame κ) (g : Group3) (i : Contact.End G) :
    multiplier G g i * multiplier G g i = 1 := by
  cases i with
  | inl c => exact sign_square g c
  | inr i => exact Cube.square g.2 _

def factorAt (E : G.ends = F.ends) (M : Motor F T ℓ o) (W : Flow.Family → ℝ)
    (j : Fin ℓ) (n : ℕ) (c : Fin 2) (i : Contact.End G) :=
  Contact.sign i * (coefficient M (Contact.move E i)).form W (n,c,j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
