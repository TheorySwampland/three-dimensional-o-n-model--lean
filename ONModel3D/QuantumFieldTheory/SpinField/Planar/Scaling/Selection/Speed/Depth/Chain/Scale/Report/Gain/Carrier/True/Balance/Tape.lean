module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Screen

/-! Augment a finite word by the private records of a kernel. Only the
original word contributes to a likelihood ratio for two inputs. -/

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

def weave (x : ↥V → F) (z : ↥V → C) (i : ↥V) := (x i,z i)

abbrev unpair (V : Finset Site) (F C : Type) : (↥V → F × C) ≃ (↥V → F) × (↥V → C) :=
  Equiv.arrowProdEquivProdArrow ↥V (fun _ => F) fun _ => C

def tape (p : Law (↥V → F)) (K : F → Law C) : Law (↥V → F × C) where
  mass x := p.mass (Prod.fst ∘ x) * (batch K (Prod.fst ∘ x)).mass (Prod.snd ∘ x)
  positive _ := mul_pos (p.positive _) ((batch K _).positive _)
  total := (Equiv.sum_comp (unpair V F C) (attach p (batch K)).mass).trans (Law.total _)

theorem tape_mean (p : Law (↥V → F)) (K : F → Law C) (g : (↥V → F × C) → ℝ) :
    (tape p K).mean g = p.mean fun x => (batch K x).mean fun z => g (weave x z) := by
  refine Eq.trans ?_ (attach_mean p (batch K) fun w => g (weave w.1 w.2))
  exact Fintype.sum_equiv (unpair V F C) _ _ fun _ => rfl

theorem tape_first (p : Law (↥V → F)) (K : F → Law C) :
    Image (tape p K) p (fun x => Prod.fst ∘ x) := by
  refine Image.of_mean fun g => ?_
  rw [tape_mean]
  exact congrArg p.mean (funext fun x => (batch K x).mean_const (g x))

theorem tape_second (p : Law (↥V → F)) (K : F → Law C) :
    Image (tape p K) (p.bind (batch K)) (fun x => Prod.snd ∘ x) := by
  refine Image.of_mean fun g => ?_
  rw [tape_mean]
  exact (p.bind_mean (batch K) g).symm

theorem tape_log (p q : Law (↥V → F)) (K : F → Law C) (x : ↥V → F × C) :
    logChange (tape p K) (tape q K) x = logChange p q (Prod.fst ∘ x) := by
  simp only [logChange,tape,mul_div_mul_right _ _ ((batch K _).positive _).ne']

theorem Close.tape {k : ℕ} {M d : ℝ} (h : Close p q k M d) (K : F → Law C) :
    Close (tape p K) (tape q K) k M d := by
  refine ⟨h.nonneg,fun x => by rw [tape_log]; exact h.uniform _,?_,?_⟩
  · rw [funext (tape_log p q K)]
    exact ((tape_first p K).moment _).mpr h.left
  · rw [funext (tape_log p q K)]
    exact ((tape_first q K).moment _).mpr h.right

variable {L : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Sensor F 0 L}

theorem field_tape (ν : ProbabilityMeasure (SpinConfiguration 2)) (P : Sensor F 0 L)
    (K : F → Law C) (V : Finset Site) :
    field ν (duo P K) V = tape (field ν P V) K := by
  ext x
  exact field_pair ν P K x

theorem field_coarse (ν : ProbabilityMeasure (SpinConfiguration 2)) (P : Sensor F 0 L)
    (K : F → Law C) (V : Finset Site) :
    field ν (coarse P K) V = (field ν P V).bind (batch K) := by
  have hs : Reads (duo P K) (coarse P K) Prod.snd := reads_last (b := id) (K := K)
    (J := K) (fun _ _ => rfl) P
  have he := hs.image ν V
  rw [field_tape] at he
  ext y
  exact (he y).symm.trans (tape_second _ _ y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
