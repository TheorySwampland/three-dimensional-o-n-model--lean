module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Tape

/-! The augmented law projects consistently when a stage is omitted or
when the earlier coordinates are forgotten. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report Reference StatisticalMechanics
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group)
open Tier (Route)
open Meet.Taylor (table)
open Real (log)
open scoped Classical

variable {F C A : Type} [Fintype F] [Fintype C] [Fintype A] {V : Finset Site}

open Meet.Taylor (logChange)
open Recovery.Letter (Sensor)
open Tier (duo coarse)
open MeasureTheory

variable {U X : Type} [Fintype U] [Fintype X] {p q : Law (↥V → F)}
    {K : F → Law C} {J : C → Law U} {b : U → A}

def extendBy (K : F → Law C) (J : C → Law U) (f : F) := attach (K f) J

def front (x : ↥V → F × C × U) (i : ↥V) : F × C := ((x i).1,(x i).2.1)

def lastWord (b : U → A) (x : ↥V → F × U) (i : ↥V) := b (x i).2

omit [Fintype F] in
theorem batch_extend (K : F → Law C) (J : C → Law U) (x : ↥V → F) :
    batch (extendBy K J) x = tape (batch K x) J := by
  ext y
  simp only [batch,extendBy,attach,Law.array,tape,Function.comp_apply,prod_mul_distrib]

theorem extended_mean (p : Law (↥V → F)) (K : F → Law C) (J : C → Law U)
    (g : (↥V → F × C × U) → ℝ) :
    (tape p (extendBy K J)).mean g = p.mean fun x => (batch K x).mean fun z =>
      (batch J z).mean fun u => g (weave x (weave z u)) := by
  rw [tape_mean]
  exact congrArg p.mean (funext fun x => by rw [batch_extend,tape_mean])

theorem front_image (p : Law (↥V → F)) (K : F → Law C) (J : C → Law U) :
    Image (tape p (extendBy K J)) (tape p K) front := by
  refine Image.of_mean fun g => ?_
  rw [extended_mean,tape_mean]
  exact congrArg p.mean (funext fun x => congrArg (batch K x).mean (funext fun z =>
    (batch J z).mean_const (g (weave x z))))

theorem tail_image (p : Law (↥V → F)) (K : F → Law C) (J : C → Law U) :
    Image (tape p (extendBy K J)) (tape (p.bind (batch K)) J) (fun x => Prod.snd ∘ x) := by
  refine Image.of_mean fun g => ?_
  rw [extended_mean,tape_mean]
  exact (p.bind_mean (batch K) (fun z => (batch J z).mean fun u => g (weave z u))).symm

omit [Fintype C] in
theorem batch_image {H : C → Law A}
    (h : ∀ z (g : A → ℝ), (J z).mean (g ∘ b) = (H z).mean g) (z : ↥V → C) :
    Image (batch J z) (batch H z) (fun u => b ∘ u) := by
  have he (i : ↥V) (a : A) : ∑ x with b x = a, (J (z i)).mass x = (H (z i)).mass a :=
    (Image.of_mean (u := b) (h (z i))) a
  refine Image.of_mean fun g => ?_
  change ∑ u : ↥V → U, (∏ i, (J (z i)).mass (u i)) * g (b ∘ u) = _
  rw [Tier.sum_push b (fun i => (J (z i)).mass) g]
  simp only [he]
  rfl

theorem terminal_image {H : C → Law A}
    (h : ∀ z (g : A → ℝ), (J z).mean (g ∘ b) = (H z).mean g) (p : Law (↥V → C)) :
    Image (tape p J) (p.bind (batch H)) (lastWord b) := by
  refine Image.of_mean fun g => ?_
  rw [tape_mean,p.bind_mean]
  exact congrArg p.mean (funext fun z => (batch_image h z).mean g)

theorem batch_steps (p : Law (↥V → F)) (K : F → Law C) (J : C → Law U) :
    (p.bind (batch K)).bind (batch J) = p.bind (batch (fun f => (K f).bind J)) := by
  rw [p.bind_assoc]
  exact congrArg p.bind (funext fun x =>
    Law.array_bind (fun i : ↥V => K (x i)) (fun _ => J))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
