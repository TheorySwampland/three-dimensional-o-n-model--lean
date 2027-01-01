module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Window

/-! An observation equal to one recovers the original lattice program on exactly the same graph and with the same inverse matrices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Critical Filter Network StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid)
open Network.Diagram
open Network.Eliminate.Wall (Test Outer)
open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Tree
open scoped Topology Classical
open Network.Eliminate (low)
variable {s : Shape} {B : ℕ} {R : Spacing} {A T : ℝ} {x : Data s}
    {ν : Collision.State} {Q : FieldLaw 2} {Δ d : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ d)]
    (hν : IsFreeBoundaryState betaChi ν)
    (e : OrthonormalBasis κ ℝ (low Q Δ d)) (F : ∀ i, κ → Test i) (G : ℕ → κ → Outer)
    (h : Fits R T A B x)
variable (z : Layer R T A B x)

variable (hone : ∀ a σ, z.read a σ = 1)

include hone in
theorem levels_one (n : ℕ) :
    levels hν e F G h z n = Tree.build hν e F G h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [levels,Tree.build,ih]
    funext i
    cases i with
    | inl i => rfl
    | inr i =>
      have he (j : Branch s) (X : Family R T B x) : join h z j X = merge h j X := by
        apply Subtype.ext
        funext σ
        change z.read _ _ * _ = _
        rw [hone,one_mul]
      rw [advance,Tree.step,he]

include hone in
theorem reading_one :
    reading hν e F G h z = Tree.value hν e F G h := by
  unfold reading rooted Tree.value Tree.result
  rw [levels_one hν e F G h z hone]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change _ * z.read none σ = _
  rw [hone,mul_one]

theorem install_one {p : Option (Chain s)} {O : Set (QFTInfra.Foundation.Point 2)}
    (g : Place R A B x p O) {v : Observable} (hm : Measurable v)
    (hb : ∀ σ, |v σ| ≤ 1) (hl : DependsOn v (Stress.position (spacing T) ⁻¹' O))
    (he : ∀ σ, v σ = 1) :
    reading hν e F G h (install h g v hm hb hl) = Tree.value hν e F G h := by
  refine reading_one _ _ _ _ _ _ (fun a σ => ?_)
  simp only [install,view]
  split
  · exact he _
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
