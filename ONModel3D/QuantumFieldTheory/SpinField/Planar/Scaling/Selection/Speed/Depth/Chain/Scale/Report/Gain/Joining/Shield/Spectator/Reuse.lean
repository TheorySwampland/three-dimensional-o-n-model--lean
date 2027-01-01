module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.OpenTest

/-! Two placements in the same lattice code have identical open readings for the same observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Tree
open Critical Filter Network StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid)
open Network.Diagram
open Network.Eliminate.Wall (Test Outer)
open scoped Topology
open Network.Eliminate (low)
open Meet.Weight (actual)

variable {s : Shape} {B : ℕ} {R : Spacing} {A : ℝ}
    {ν : Collision.State} {Q : FieldLaw 2} {Δ d : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ d)] {e : OrthonormalBasis κ ℝ (low Q Δ d)}
    {F : ∀ i, κ → Test i} {G : ℕ → κ → Outer}
    {S : LatticeFamily} {p : RealTest} {U : Set (FieldLaw 2)}
    {s₀ ℓ β b M C q : ℝ} {H : ℝ → ℝ} {w J : ℕ → ℝ}

open QFTInfra.Foundation (Point)
open Eliminate.Wall (channel)
open scoped Ring
open Recovery.Strong.Magnetic (info local_lattice)
open Zoom (views project bounded_project)
variable {O : Set (Point 2)} {z : Spacing → Spacing}
    {hν : IsFreeBoundaryState betaChi ν} {D K L T : ℝ} {x : Data s}
    {i : Option (Chain s)} {h : Fits R T A B x}

variable {y : Data s} {h' : Fits R T A B y} {g : Place R A B x i O} {g' : Place R A B y i O}
theorem reuse (hν : IsFreeBoundaryState betaChi ν)
    (e : OrthonormalBasis κ ℝ (low Q Δ d)) (F : ∀ j, κ → Test j) (G : ℕ → κ → Outer)

    (h : Fits R T A B x) (h' : Fits R T A B y)
    (g : Place R A B x i O) (g' : Place R A B y i O)
    (hc : code R T B x = code R T B y) (v : LocalBall T O) :
    opened hν e F G h g v = opened hν e F G h' g' v := by
  let z := install h g v.val v.property.1 v.property.2.1 v.property.2.2
  let z' := install h' g' v.val v.property.1 v.property.2.1 v.property.2.2
  have hz : z.read = z'.read := by
    funext a
    simp only [z,z',install,view,basePoint,same_anchor hc]
  have hs (n : ℕ) (j : Branch s) :
      (levels hν e F G h z n j).val = (levels hν e F G h' z' n j).val := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      cases j with
      | inl j => exact same_leg hν hc j
      | inr j =>
        refine same_packet e F G (congrFun (same_entry hc) (.inr j)) h.pos
          (X := join h z (.inr j) (levels hν e F G h z n))
          (Y := join h' z' (.inr j) (levels hν e F G h' z' n)) ?_ _
        funext σ
        change z.read _ _ * _ = z'.read _ _ * _
        rw [hz,same_merge h h' hc (.inr j) ih]
  change mean ν z (rooted hν e F G h z) = mean ν z' (rooted hν e F G h' z')
  unfold mean rooted
  rw [hz]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  refine congrArg (· * z'.read none σ) (prod_congr (same_children h h' hc none) fun j _ => ?_)
  rw [hs,same_anchor hc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
