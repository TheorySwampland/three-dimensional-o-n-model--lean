module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Regroup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Readout.Stationary

/-! A stationary source only supplies one finite conditional prediction bound at each adjacent pair. The other side of the comparison retains its original sensor chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Filter Meet MeasureTheory StatisticalMechanics Reference
open Carrier.Tier (Route coarse duo Masks)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open UniqueCFT.Report (Law)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2

variable {F B A : Type}
    [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]

def ScreenAt (z : Letters (F × B)) (a C : ℝ) :=
  ∀ h : ℕ, 16 ≤ h → Fees z h (C * Real.exp (-(a*h)))

def Barriers (a C : ℝ) :
    ∀ {F : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F],
      Route A F → Letters F → Prop
  | _, _, _, _, _, @Route.last _ _ _ _ _ _ _ K, x =>
    ∀ z q, Link K x z q → ScreenAt z a C
  | _, _, _, _, _, @Route.next _ _ _ _ _ _ _ _ _ _ _ _ K r, x =>
    ∀ z q, Link K x z q → ScreenAt z a C ∧ Barriers a C r q

variable {ν : ProbabilityMeasure Ω} {m j k K : ℕ} {r : Route A (Word A m)}
    {η κ α D : ℝ} {p : ℕ → Letters A}

def Shielded (r : Route A (Word A m)) (p : Letters A) (a C : ℝ) :=
  ∀ x, Packed p x → Barriers a C r x

structure Fixed (m : ℕ) (r : Route A (Word A m)) (κ α D : ℝ) (p : Letters A) : Prop where
  homogeneous : Homogeneous p
  lower : Lower p κ
  fixed : ∀ x, Packed p x → entries p = outputTable x r.kernel
  shield : Shielded r p α D

def Leading (ν : ProbabilityMeasure Ω) (m : ℕ) (r : Route A (Word A m))
    (η κ α D : ℝ) (P : Letters A → Prop) (K : ℕ) (p : ℕ → Letters A) : Prop :=
  Backed ν m r η κ K p ∨ (Fixed m r κ α D (p 0) ∧ (∀ i ≤ K, p i = p 0) ∧ P (p 0))

theorem Leading.interval {P : Letters A → Prop} (h : Leading ν m r η κ α D P K p)
    (hj : j+k ≤ K) : Leading ν m r η κ α D P k (fun i => p (j+i)) := by
  rcases h with h | ⟨h,hp,ht⟩
  · exact Or.inl (h.interval hj)
  right
  simp only [hp j (by omega : j ≤ K),Nat.add_zero]
  exact ⟨h,fun _ hi => hp _ (by omega),ht⟩

def Inversion (e : A ≃ A) (p : Letters A) :=
  ∀ {N : ℕ} (y : Word A N), entries p (box N) (fun i => e (y i)) = entries p (box N) y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
