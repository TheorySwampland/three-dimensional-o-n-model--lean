module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Similarity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Print.Printed

/-! The stationary value of a marked word uses the moving kernel and the unit attached to each leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Network.Flow (Frame)
open Network.Flow.Mark (Book moment token gram)
open Critical.Interaction (Kernel)
open Letter.Period.Magnetic.Print (canonical)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {K : Kernel 2} {δ : ℝ}
    {b : Book κ} {t : F.Tone}

def stationaryPoint (K : Kernel 2) (δ : ℝ) (b : Book κ) (t : F.Tone) (w : Words t) : ℝ :=
  moment (Network.Flow.Grade.law K δ) (Network.Flow.Mark.Source.list (b.labels F.ratio (Tree.drawing t.val.val)) w)

omit [Fintype κ] in
theorem stationaryPoint_eq (K : Kernel 2) (δ : ℝ) (b : Book κ) (t : F.Tone) :
    stationaryPoint K δ b t =
      fun w : Words t => Network.Flow.Grade.law K δ (w.map (token ℝ ∘ b.labels F.ratio (Tree.drawing t.val.val))).prod := by
  funext w
  rw [stationaryPoint,moment,Network.Flow.Mark.Source.list_word]

variable [DecidableEq κ] {D : Module.End ℝ (κ → ℝ)}

theorem stationary_realization
    (hc : (Stress.magneticExtension K).IsConformal (fun _ => δ))
    (he : F.ends = b.ends)
    (hd : ∀ y, gram F (Network.Flow.Grade.law K δ) (D y) = y)
    (hm : ∀ i j, |Book.entry D i j| ≤ 2) (t : F.Tone) :
    ∃ r : Realization b t, r.point = stationaryPoint K δ b t ∧
      r.value = canonical b F (Network.Flow.Grade.law K δ) D t.val.val := by
  let u := stationaryPoint K δ b t
  let a : Gates t → ℝ := Book.key D
  have h (i : Network.Diagram.Chain (form t)) (j : ℕ) :
      (wall b t i j).Exact u (Matrix.of fun x y => a (i,j,x,y)) := by
    constructor
    · rw [show u = _ from stationaryPoint_eq K δ b t]
      exact Book.matrix (b := b) (D := D) (F := F) (L := Network.Flow.Grade.law K δ) he hd
        (Network.Flow.Grade.law_similar hc) (Tree.drawing t.val.val) i j
    intro x y
    rw [WordJet.realNorm_eq]
    exact hm x y
  let r : Realization b t := ⟨u,a,fun i j _ => h i j⟩
  refine ⟨r,rfl,?_⟩
  have hf : assign (t := t) u a = Cut.Free.slot (Network.Flow.Grade.law K δ)
      (b.labels F.ratio (Tree.drawing t.val.val)) a := by
    funext v
    rw [show u = _ from stationaryPoint_eq K δ b t]
    cases v <;> rfl
  change (code b t).finish (RingHom.id ℝ) (assign (t := t) u a) = _
  rw [hf]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
