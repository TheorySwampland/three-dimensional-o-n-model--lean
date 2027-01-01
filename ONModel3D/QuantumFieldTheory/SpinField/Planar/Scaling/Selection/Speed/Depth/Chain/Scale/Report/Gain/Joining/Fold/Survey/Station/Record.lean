module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Station.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Station.Variation

/-! Read a test on the common coarse record and two private draws. Its second coordinate may depend on the base. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction

open Finset Reference WordJet
open Radial.Magnetic.Word.Random (Kernel)
open Radial.Magnetic.Word.Ring (swap exchange)
open UniqueCFT.Report (Law)
open scoped Classical

variable {B I J : Type} [Fintype B] [Fintype I] [Fintype J] {ε : ℝ}
    {q : B × I × J → ℝ}

open Trace (Local)
open Carrier.Balance (batch)

variable {A C : Type} {V L W O : Finset Site}
    {π : Trace.Pattern C V → B} {F : Kernel (Trace.Pattern A V) I}
    {G : Kernel (Trace.Pattern A V × B) J}

def record (π : Trace.Pattern C V → B) (F : Kernel (Trace.Pattern A V) I)
    (G : Kernel (Trace.Pattern A V × B) J) (f : B × I × J → ℝ) : Probe A C V :=
  fun u x y => apply F u fun i => apply G (x,π y) fun j => f (π y,i,j)

omit [Fintype B] in
theorem record_bound (hF : Local L F.mass)
    (hG : ∀ b, Local O (fun x => G.mass (x,b)))
    {f : B × I × J → ℝ} (hf : ∀ t, |f t| ≤ 1) : Bounded L O (record π F G f) := by
  constructor
  · intro x y u v huv
    simp only [record,apply,hF u v huv]
  · intro u y x x' hx
    have he : G.mass (x,π y) = G.mass (x',π y) := hG (π y) x x' hx
    simp only [record,apply,he]
  exact fun _ _ _ => apply_bound _ _ fun _ => apply_bound _ _ fun _ => hf _

omit [Fintype B] in
theorem average_record (U : Kernel B I) (f : B × I × J → ℝ)
    (x : Trace.Pattern A V) (y : Trace.Pattern C V) :
    record π F G (average U f) x x y =
      apply U (π y) (fun i => apply G (x,π y) fun j => f (π y,i,j)) := by
  exact (apply_const F x (apply G (x,π y) fun j =>
    apply U (π y) fun i => f (π y,i,j))).trans
      (apply_comm U (π y) G (x,π y) (fun i j => f (π y,i,j))).symm

variable [Fintype A] [Fintype C] {R : Kernel (Trace.Pattern C V) (Trace.Pattern A V)}

omit [Fintype B] in
theorem recorded (p : Law (Trace.Pattern A V)) (K : A → Law C)
    {M : Kernel B (Trace.Pattern A V)} (he : R.mass = M.mass ∘ π)
    (f : B × I × J → ℝ) :
    replace p K R (record π F G f) =
      sample p K (record π F G (average (bind M F) f)) := by
  refine congrArg p.mean (funext fun x => congrArg (batch K x).mean (funext fun y => ?_))
  rw [average_record,apply_bind]
  simp only [record,apply,he,Function.comp_apply]

theorem recorded_mix [Nonempty C] {p : Law (Trace.Pattern A V)} {K : A → Law C}
    (ha : Accurate p K R L O ε)
    (hl : Radial.Magnetic.Word.Cross.Reads π R.mass)
    (hF : Local L F.mass) (hG : ∀ b, Local O (fun x => G.mass (x,b)))
    (hq : ∀ t, 0 ≤ q t)
    (he : ∀ f : B × I × J → ℝ, sample p K (record π F G f) = ∑ t, q t * f t) :
    WordJet.Shield.mix univ q Prod.fst Radial.Magnetic.Word.Ring.swap (4*ε) := by
  obtain ⟨M,hM⟩ := R.lift hl
  apply product_mix hq (bind M F)
  intro f hf
  have hb := ha (record π F G f) (record_bound hF hG hf)
  rw [recorded p K hM,he,he] at hb
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction
end
