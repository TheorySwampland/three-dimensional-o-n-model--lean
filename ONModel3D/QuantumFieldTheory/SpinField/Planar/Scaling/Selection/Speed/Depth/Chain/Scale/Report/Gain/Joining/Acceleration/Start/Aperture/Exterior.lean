module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Scene
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Arm

/-! An ordinary exterior test appears only in the final magnetic evaluation. It does not change the internal contractions of any marked sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Network Network.Flow
open Network.Flow.Mark (Book Space word Leg)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Insertion
open Letter.Period.Magnetic.Insertion.Tree.Route (hit)
open Letter.Period.Magnetic.Insertion.Chain (up down any_cut)
open Letter.Period.Magnetic.Insertion.Tree.Route.Remote (count_left count_right count_drop)
open Network.Flow.Room (Cut Proper)
open Finset Filter
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J] [Fintype κ]
    (b : Book κ) (L : Space J →ₗ[J] J) (K : Point 2 → Space J →ₗ[J] J)
    (D : Module.End J (κ → J)) (C : ℕ → Point 2 → Matrix κ κ J)
    {F : Network.Flow.Frame κ} (N : Tuning κ) (z : Spherical.Atlas.Space)
    {w : Family} {n : ℕ} {a : Fin w.1} {g : Sphere}
    (hf : Fit F) (he : F.ends = b.ends) (hp : Slot.Placement F (1/3))
    (c : ℕ → J)

local notation "t₀" => Clip.width F N
local notation "k₀" => (fun j y => sensor z (t₀ j) (t₀ j) y)
local notation "K₀" => (fun j y => test L K (t₀ j) (t₀ j) (c j) z y)
local notation "P₀" => (fun y => Chain.root b L (K y) D y 0 (F := F))
local notation "R₀" => (fun j y => Chain.root b L (K₀ j y) D y (C j y) (F := F))

open Letter.Period.Magnetic.Insertion.Tree (Branch Template)
open Letter.Period.Magnetic.Insertion.Tree.Route (sample physical base_eq)
open Network.Flow.Mark (token)
variable {Ω : Set (Point 2)} {O : Family}
def Exterior (F : Network.Flow.Frame κ) (Ω : Set (Point 2)) (w O : Family) : Prop :=
  Plain O ∧ Proper F O ∧ (∀ i j, Apart F.protect F.ratio.val (w.2 i) (O.2 j)) ∧ Gap Ω O

omit [Fintype κ] in
theorem Exterior.proper (h : Exterior F Ω w O) (hw : Proper F w) : Proper F (join w O) :=
  ⟨hw.legal.join h.2.1.legal (fun i j => Or.inl (h.2.2.1 i j)),
    Slot.tuned_join F hw.tuned h.2.1.tuned⟩

omit [Fintype κ] in
theorem Exterior.score (h : Exterior F Ω w O) :
    ∀ᶠ j in atTop, ∀ y ∈ Ω, Clip.score (k₀ j y) (join w O) = Clip.score (k₀ j y) w := by
  filter_upwards [Gap.score F N z h.2.2.2 h.1] with j hj y hy
  rw [Clip.score_join,hj y hy,add_zero]

variable (H : Space J →ₗ[J] J) (A : Matrix κ κ J) (y : Point 2)

def outerRoot (F : Network.Flow.Frame κ) (w : Family) (t : Space J) :=
  ((Template.read L H).adjoining t).root (Letter.Period.Magnetic.Insertion.Tree.Route.sample b L H D A y F w)

include hf

theorem Exterior.branch (h : Exterior F Ω w O) :
    Letter.Period.Magnetic.Insertion.Tree.Route.sample b L H D A y F (join w O) = Letter.Period.Magnetic.Insertion.Tree.Route.sample b L H D A y F w *
      Branch.leaf (word J O) := by
  have ht := Letter.Period.Magnetic.Insertion.Tree.Route.separate
    (Letter.Period.Magnetic.Insertion.Tree.Route.physical b L H D A) (token J) y (Room.of_fit hf) h.2.2.1
  exact ht.trans (congrArg (_ * ·) (Chain.plain b L H D y A hf h.1 h.2.1.legal))

theorem Exterior.root_eq (h : Exterior F Ω w O) :
    Chain.root b L H D y A (F := F) (join w O) = outerRoot b L D H A y F w (word J O) := by
  rw [Chain.root,h.branch b L D hf H A y]
  exact (Template.read L H).root_mul _ (Branch.leaf_outside _)

theorem Exterior.static (h : Exterior F Ω w O) (hw : Proper F w) :
    b.state L D F (join w O) = b.state L D F w * word J O := by
  rw [← Letter.Period.Magnetic.Insertion.Tree.Route.base_eq b L L D 0 0 hf (h.proper hw).legal,
    h.branch b L D hf L 0 0,← Letter.Period.Magnetic.Insertion.Tree.Route.base_eq b L L D 0 0 hf hw.legal]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
