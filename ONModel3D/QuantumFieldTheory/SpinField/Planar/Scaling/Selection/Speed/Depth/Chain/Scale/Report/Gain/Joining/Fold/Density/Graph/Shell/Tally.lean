module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shell.Shift

/-! Keep the actual period of a boundary column inside the half-discounted integral over shells. The sum at the identity period agrees with the original static product at every width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shell

open Filter Network MeasureTheory
open Network.Flow (Frame Wide Symbol Weight)
open Fold.Time
open Real (exp log)
open scoped Topology

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables} {δ : ℝ} {b : P → ℝ}
    {Y : F.Quantity o P}


variable (h : Margin F δ) (hy : Timed F (Time.discount F δ) b Y)
    (hb : Measurable b) (hp : ∀ p, 0 < b p)
    (out : Bool) (d : ℕ) (S : F.Quantity o (Q × ℕ)) (c : Weight Q)
    (G : F.Quantity o ℕ) (hG : G.weight = Weight.one) {f : P → Q}
    (hf : Measurable f) (hY : Y.weight = Weight.one)

def term : F.Quantity o (Q × ℕ) :=
  (F.scale S (c.pull Prod.fst measurable_fst) (fun p => F.puff p.2) F.measurable_puff).weigh
    (G.pull Prod.snd measurable_snd) (Symbol.pull_one hG _ _)

def row (hf : Measurable f) : F.Quantity o (P × ℕ) :=
  (term S c G hG).pull (fun p => (f p.1,p.2))
    ((hf.comp measurable_fst).prodMk measurable_snd)

theorem term_integral (T : F.Tables) (u : Wide) (q : Q) :
    (F.tally S c G hG).map T (u,q) =
      ∫ j : ℕ, (1/2:ℝ)^j * (term S c G hG).map T (u,q,j) ∂Measure.count := by
  change (∫ j : ℕ, (1/2:ℝ)^j * (1 * (term S c G hG).map T (u,q,j)) ∂Measure.count) = _
  simp only [one_mul]

set_option maxHeartbeats 1600000 in
def apply_tally (h : Margin F δ)
    (hr : Timed F (Time.discount F δ) (stretch b) (Y.pull Prod.fst measurable_fst))
    (S : F.Quantity o (Q × ℕ)) (c : Weight Q)
    (G : F.Quantity o ℕ) (hG : G.weight = Weight.one) {f : P → Q}
    (hf : Measurable f) (hY : Y.weight = Weight.one) : Timed F (Time.discount F δ) b
    (((F.tally S c G hG).pull f hf).weigh Y hY) := by
  let z := shell_price b
  let a := hr.left_weigh (row S c G hG hf) (Symbol.pull_one hY _ _)
  refine ⟨fun T => z.op (a.map T),(z.op.analyticAt _).comp a.analytic,?_⟩
  intro T u p
  have he := z.exchange a h.unit T u p
  suffices h₀ : (∫ j : ℕ, (1/2:ℝ)^j *
    (((row S c G hG hf).weigh (Y.pull Prod.fst measurable_fst)
      (Symbol.pull_one hY _ _)).map T (u,p,j)) ∂Measure.count) =
    (((F.tally S c G hG).pull f hf).weigh Y hY).map T (u,p) by
    rw [← h₀]
    exact he
  change (∫ j : ℕ, (1/2:ℝ)^j *
    ((1 * (term S c G hG).map T (u,f p,j)) * (1 * Y.map T (u,p))) ∂Measure.count) =
    (1 * (F.tally S c G hG).map T (u,f p)) * Y.map T (u,p)
  simp only [term_integral,one_mul]
  rw [← integral_mul_const]
  simp only [mul_assoc]

def tally (h : Margin F δ) (hy : Timed F (Time.discount F δ) b Y)
    (hb : Measurable b) (hp : ∀ p, 0 < b p)
    (out : Bool) (d : ℕ) (S : F.Quantity o (Q × ℕ)) (c : Weight Q)
    (G : F.Quantity o ℕ) (hG : G.weight = Weight.one) {f : P → Q}
    (hf : Measurable f) (hY : Y.weight = Weight.one) : Timed F (Time.discount F δ) b
    (((F.tally S c G hG).pull f hf).weigh Y hY) :=
  apply_tally h (shift h hy hb hp out d) S c G hG hf hY

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shell
end
