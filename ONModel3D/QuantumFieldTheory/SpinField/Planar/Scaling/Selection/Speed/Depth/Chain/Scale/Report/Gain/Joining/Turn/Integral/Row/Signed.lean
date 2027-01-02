module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Row.Evaluate

/-! Test the two finite node lists by one function. The lists may contain repetitions and need not be stable under the group action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Row

open Finset Network Network.Flow
open Mark (Space word)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3)
open Calibration.Symmetry
open Experiment.Price (action_plain plain_turn rotate)
open Turn.Column (readNodes read_word)
open Mark.Group.Band (Covariant)
open Network.Eliminate (low bandTurn)
open Critical
open Calibration.Parent.Seed
open scoped Classical RealInnerProductSpace

variable {κ ι : Type} [Fintype κ] [Fintype ι] {Q : FieldLaw 2} {Δ P : ℝ}
    {sp : Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {u : κ → ι → ℝ} {w : ι → Flow.Family}

omit [Fintype ι] in
theorem combine {α : Type} (x y : ι → α) (p q : ι → ℝ)
    (hp : ∀ i j, x i = x j → p i = p j)
    (hq : ∀ i j, y i = y j → q i = q j)
    (h : ∀ i j, x i = y j → p i = q j) :
    ∃ f : α → ℝ, (∀ i, f (x i) = p i) ∧ ∀ i, f (y i) = q i := by
  let f (z : α) := if hy : ∃ j, y j = z then q hy.choose
    else if hx : ∃ i, x i = z then p hx.choose else 0
  have hy (i : ι) : f (y i) = q i := by
    have hs : ∃ j, y j = y i := ⟨i,rfl⟩
    rw [show f (y i) = q hs.choose by unfold f; rw [dite_eq_left hs]]
    exact hq _ _ hs.choose_spec
  refine ⟨f,fun i => ?_,hy⟩
  by_cases hr : ∃ j, y j = x i
  · obtain ⟨j,hj⟩ := hr
    rw [← hj,hy,h i j hj.symm]
  have hs : ∃ j, x j = x i := ⟨i,rfl⟩
  unfold f
  rw [dite_eq_right hr,dite_eq_left hs]
  exact hp _ _ hs.choose_spec

theorem square (g : Group3) (w : Flow.Family) : polarity g.2 w * polarity g.2 w = 1 := by
  rw [← sq,← sq_abs,Mark.Orbit.abs_polarity,one_pow]

theorem signed (hw : ∀ i, Plain (w i))
    (hx : Covariant sp e (fun i => ∑ j, u i j • word ℝ (w j))) (g : Group3)
    (ε : ℝ) (p q : ι → ℝ)
    (hp : ∀ i j, nodes (w i) = nodes (w j) → p i = p j)
    (hq : ∀ i j, nodes (w i) = nodes (w j) → q i = q j)
    (hs : ∀ i j, nodes (w i) = nodes (w j) → polarity g.2 (w i) = polarity g.2 (w j))
    (he : ∀ i j, (nodes (w i)).image (Cube.item g) = nodes (w j) →
      p i = polarity g.2 (w i) * ε * q j) :
    rotate sp e g (fun i => ∑ j, u i j * p j) = ε • (fun i => ∑ j, u i j * q j) := by
  obtain ⟨f,h₁,h₂⟩ := combine (fun i => (nodes (w i)).image (Cube.item g))
    (fun i => nodes (w i)) (fun i => polarity g.2 (w i) * p i) (fun j => ε * q j)
    (fun i j hij => by
      have hh := image_injective (Cube.injective g) hij
      rw [hp i j hh,hs i j hh]) (fun i j hij => congrArg _ (hq i j hij))
    (fun i j hij => by rw [he i j hij,← mul_assoc,← mul_assoc,square,one_mul])
  have h₃ := evaluate hw hx g f
  have h₄ (j : ι) : polarity g.2 (w j) * f ((nodes (w j)).image (Cube.item g)) = p j := by
    rw [h₁,← mul_assoc,square,one_mul]
  simp only [h₄,h₂] at h₃
  rw [h₃]
  funext i
  rw [Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun j _ => mul_left_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Row
end
