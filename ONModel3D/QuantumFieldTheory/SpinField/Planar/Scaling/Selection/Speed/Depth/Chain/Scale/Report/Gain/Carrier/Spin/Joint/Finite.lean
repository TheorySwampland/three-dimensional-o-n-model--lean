module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sensor.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Push.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Vector

/-! A finite restart remains a continuous function of finitely many
field evaluations. No common bound on their number is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint

open Critical Reference MeasureTheory Stress
open Selection.Letter.Packet (Sensor.step)
open Selection.Letter.Packet.Field (probability)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A : Type} [Fintype A] {m : ℕ} {U : Reader A}

def FiniteReader (U : Reader A) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (f : I → SpinTest 2) (P : (I → ℝ) → Law A),
    (∀ a, Continuous fun x => (P x).mass a) ∧ (∀ ω, U.law ω = P fun i => ω (f i))

theorem vector {I : Type} [Fintype I] (f : I → RealTest) (P : (I × Fin 2 → ℝ) → Law A)
    (h : ∀ a, Continuous fun x => (P x).mass a) :
    FiniteReader (Meet.Restart.Vector.reader f P h) :=
  ⟨I × Fin 2,inferInstance,fun i => componentTest (N := 2) i.2 (f i.1),P,h,fun _ => rfl⟩

theorem FiniteReader.next (h : FiniteReader U) (Δ : ℝ) (K : Channel (width m) A) :
    FiniteReader (Selection.Letter.Packet.Sensor.step Δ K U) := by
  obtain ⟨I,hi,f,P,hP,hU⟩ := h
  let g (i : ↥K.cell × I) := Dilation.pull (Recovery.Letter.Restart.wide m)
    (Reference.translate i.1.val (f i.2))
  let d := (width m:ℝ)^3 / (width m:ℝ)^Δ
  let Q (x : ↥K.cell × I → ℝ) (i : ↥K.cell) := P fun j => d*x (i,j)
  refine ⟨↥K.cell × I,inferInstance,g,fun x => (Law.array (Q x)).bind K.rule,fun a => ?_,fun ω => ?_⟩
  · refine continuous_finsetSum _ fun y _ => Continuous.mul ?_ continuous_const
    exact continuous_finsetProd _ fun i _ => (hP (y i)).comp
      (continuous_pi fun j => continuous_const.mul (continuous_apply (i,j)))
  · unfold Selection.Letter.Packet.Sensor.step
    dsimp only
    refine congrArg (fun z => (Law.array z).bind K.rule) (funext fun i => ?_)
    exact hU _

theorem FiniteReader.iterate (h : FiniteReader U) (Δ : ℝ) (K : Channel (width m) A) (k : ℕ) :
    FiniteReader ((Selection.Letter.Packet.Sensor.step Δ K)^[k] U) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.next Δ K

theorem FiniteReader.word (h : FiniteReader U) (S : Finset Site) (y : ↥S → A) :
    ∃ (I : Type) (_ : Fintype I) (f : I → SpinTest 2) (P : (I → ℝ) → ℝ),
      Continuous P ∧ (∀ ω, probability U S y ω = P fun i => ω (f i)) := by
  obtain ⟨I,hi,f,P,hP,hU⟩ := h
  let g (i : ↥S × I) := Reference.translate i.1.val (f i.2)
  refine ⟨↥S × I,inferInstance,g,fun x => ∏ i : ↥S, (P fun j => x (i,j)).mass (y i),?_,fun ω => ?_⟩
  · exact continuous_finsetProd _ fun i _ => (hP (y i)).comp
      (continuous_pi fun j => continuous_apply (i,j))
  · exact Finset.prod_congr rfl fun i _ => congrArg (fun p : Law A => p.mass (y i))
      (hU (ω.comp (Reference.translate i.val)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint
end
