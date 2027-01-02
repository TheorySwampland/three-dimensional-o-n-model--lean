module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround.Weaken

/-! Read the same open marked state on both actual protection budgets with the same book, ratio, and inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround

open Network Network.Flow Network.Flow.Mark Spherical
open QFTInfra.Foundation (Point)
open Mark.Tree (nodes mem_nodes children mem_children Evaluates)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {c : Point 2} {r d b : ℝ}
    {w z : Network.Flow.Family} {R A B : ℝ} {i j : Item}

theorem daughters (hA : 1 ≤ A) (hB : A ≤ B) (hR : 1 ≤ R) (h : Legal B R w.2)
    (p : Option Item) : children A R (nodes w) p = children B R (nodes w) p := by
  ext j
  rw [mem_children,mem_children]
  refine and_congr_right fun hj => ?_
  cases p with
  | none =>
    exact forall_congr' fun i => forall_congr' fun hi =>
      not_congr (orders hA hB hR h hj hi)
  | some i =>
    refine and_congr_right fun hi => ?_
    refine and_congr (orders hA hB hR h hj hi) ?_
    exact forall_congr' fun k => forall_congr' fun hk =>
      imp_congr (orders hA hB hR h hj hk) (not_congr (orders hA hB hR h hk hi))

theorem compatible {X : Type} [CommMonoid X] {f : Item → X → X} {a : X}
    (hA : 1 ≤ A) (hB : A ≤ B) (hR : 1 ≤ R) (h : Legal B R w.2)
    (he : Evaluates B R f (nodes w) a) : Evaluates A R f (nodes w) a := by
  obtain ⟨u,hu,he⟩ := he
  refine ⟨u,fun i hi => ?_,?_⟩
  · rw [hu i hi,Tree.product,Tree.product,daughters hA hB hR h]
  rw [he,Tree.product,Tree.product,daughters hA hB hR h]

variable [Fintype κ] (s : Mark.Book κ) (L : Mark.Space ℝ →ₗ[ℝ] ℝ)
    (D : Module.End ℝ (κ → ℝ))

theorem same_state (hf : Fit F) (hg : Fit G) (hA : F.protect ≤ G.protect)
    (he : F.ratio.val = G.ratio.val) (hw : Legal G.protect G.ratio.val w.2) :
    s.state L D F w = s.state L D G w := by
  have h := weaken_legal hf.one hA G.ratio_ge hw
  rw [← he] at h
  refine (s.evaluates L D hf h).unique ?_ hf.one F.ratio_ge
  rw [show F.ratio = G.ratio from Subtype.ext he]
  exact compatible hf.one hA G.ratio_ge hw (s.evaluates L D hg hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround
end
