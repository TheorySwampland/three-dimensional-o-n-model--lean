module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Gram

/-! Make a relay from a single measured law. Both signed templates
and the formal inverse at an active cut are exactly those of its two
menus. No observation is required past the final cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout.Context

open Critical Reference Network TreeJet WordJet
open Network.Flow.Mark (Book)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A κ : Type} [Fintype A] [Fintype κ] [DecidableEq κ]
    {m N j B n i : ℕ} {R ρ r : Spacing} {ε : ℝ}
    {K : Channel (width m) A} {F : Flow.Frame κ} {b : Book κ} {p : Site}
    (h : Context K N j B n p R ρ F b ε r) (Q : Model (↥(domain m j) → A))
    (f : ℕ → Readout A Direction m N j ρ) (g : ℕ → Readout A ℝ m N j ρ)

def system : Relay.System (↥(domain m j) → A) κ where
  law := Q
  inside t := if ht : t < n then fun z => (h.inside ht.le (f t) (g t) z).value else 0
  outside t := if ht : t ≤ n then fun z => (h.outside ht (f t) (g t) z).value else 0
  inverse t := if ht : t < n then fun z v => Arm.inverse (Layout.gram Q
    (h.inside ht.le (f t) (g t)) (h.outside ht.le (f t) (g t))) z v else 0

theorem system_inside (hi : i < n) (z : κ) :
    (h.system Q f g).inside i z = (h.inside hi.le (f i) (g i) z).value := by
  simp only [system,dite_eq_left hi]

theorem system_terminal (hi : i ≤ n) (z : κ) :
    (h.system Q f g).outside i z = (h.outside hi (f i) (g i) z).value := by
  simp only [system,dite_eq_left hi]

theorem system_outside (hi : i < n) (z : κ) :
    (h.system Q f g).outside i z = (h.outside hi.le (f i) (g i) z).value :=
  h.system_terminal Q f g hi.le z

theorem system_inverse (hi : i < n) :
    (h.system Q f g).inverse i = Arm.inverse (Layout.gram Q
      (h.inside hi.le (f i) (g i)) (h.outside hi.le (f i) (g i))) := by
  funext z v
  simp only [system,dite_eq_left hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout.Context
end
