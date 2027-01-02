module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Old
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Number

/-! Record the geometric scale of each continuous label as well as its reference unit. For chain letters the scale is the printed sphere radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Network Network.Flow Network.Flow.Mark
open WordJet (Direction)
open QFTInfra.Foundation (Point radius)
open Magnetic.Word.Geometry (Ready)
open Limb (lettersAt)
open Contact (Words)
open scoped Classical

variable {κ : Type} {F : Frame κ} {b : Book κ} {t : F.Tone} {j P : ℕ}
    {z : Point 2} {ε R : ℝ} {u : Words t} {w : Multiset Leg}
    {O : Multiset Leg → Prop}
    {L L' : Space Direction →ₗ[Direction] Direction}

open Critical (Spacing)
open Magnetic.Word.Geometry (Allowed scene)
open Flow.Mark.Tree (data item item_draw)
open Flow.Slot (shrinkBy)
variable {v v₀ v₁ : Flow.Family} {i h : Item} {q : Leg} {d B : ℝ} {τ : Spacing}
    {a : Cut.Atom (Contact.form t)} {p : ℕ}

def AtScale (τ : Spacing) (B : ℝ) : Item → Leg → ℝ → Prop
  | .inl y, q, d => q = y ∧ d = y.2.1.val
  | .inr (z,r,n), q, d =>
    ∃ l ≤ n, d = r.val * B^l ∧ q.2.1.val = d * τ.val ∧
      ∃ y : Point 2, radius y ≤ 4 ∧ q.1 = z + d • y

def Appears (τ : Spacing) (B : ℝ) (v : Flow.Family) (q : Leg) (d : ℝ) : Prop :=
  ∃ i : Fin v.1, AtScale τ B (v.2 i) q d

def scale (t : F.Tone) (a : Cut.Atom (Contact.form t)) :=
  Magnetic.Word.Geometry.unit F.ratio.val (scene t) a

theorem appears (b : Book κ) (ha : Allowed a) :
    Appears b.unit F.ratio.val t.val.val (lettersAt b t a) (scale t a) := by
  rcases a with i|⟨i,n,y,c⟩
  · let r := (Sum.inl i : Diagram.Branch (Contact.form t))
    refine ⟨owner (kinds t.val.val) (Diagram.first r),?_⟩
    rw [← item_draw t.val.val r]
    exact ⟨rfl,rfl⟩
  let r := (Sum.inr i : Diagram.Branch (Contact.form t))
  refine ⟨owner (kinds t.val.val) (Diagram.first r),?_⟩
  rw [← item_draw t.val.val r]
  exact ⟨n,Nat.le_of_lt_succ ha.1,rfl,rfl,y,ha.2,rfl⟩

theorem Appears.atom (h : Appears b.unit F.ratio.val t.val.val q d) :
    ∃ a : Cut.Atom (Contact.form t), Allowed a ∧ lettersAt b t a = q ∧ scale t a = d := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨r,hr⟩ := Flow.Mark.Tree.owner_first (kinds t.val.val) (i := j)
  rw [← hr,← item_draw] at hj
  rcases r with i | i
  · change q = (Flow.Mark.Tree.data t.val.val).1 i ∧ d = ((Flow.Mark.Tree.data t.val.val).1 i).2.1.val at hj
    exact ⟨.inl i,True.intro,hj.1.symm,hj.2.symm⟩
  obtain ⟨l,hl,hd,hu,y,hy,he⟩ := hj
  refine ⟨.inr (i,l,y,q.2.2),⟨Nat.lt_succ_of_le hl,hy⟩,?_,hd.symm⟩
  rw [hd] at hu he
  exact Prod.ext he.symm (Prod.ext (Subtype.ext hu.symm) rfl)

theorem AtScale.resize (h : AtScale τ B i q d) (a : Spacing) :
    AtScale τ B (i.scale a) (resizeLeg a q) (a.val*d) := by
  rcases i with i | ⟨z,r,n⟩
  · obtain ⟨rfl,rfl⟩ := h
    exact ⟨rfl,rfl⟩
  obtain ⟨l,hl,hd,hu,y,hy,he⟩ := h
  refine ⟨l,hl,?_,?_,y,hy,?_⟩
  · exact (congrArg (a.val * ·) hd).trans (mul_assoc ..).symm
  · exact (congrArg (a.val * ·) hu).trans (mul_assoc ..).symm
  change a.val • q.1 = _
  rw [he,smul_add,smul_smul]

theorem Appears.resize (h : Appears τ B v q d) (a : Spacing) :
    Appears τ B (shrinkBy a v) (resizeLeg a q) (a.val*d) := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j,hj.resize a⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
