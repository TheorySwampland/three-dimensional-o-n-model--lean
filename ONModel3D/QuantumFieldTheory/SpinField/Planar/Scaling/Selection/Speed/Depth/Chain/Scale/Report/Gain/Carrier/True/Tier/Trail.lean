module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Duo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Level

/-! A private chain of reports in each cell. The main letter and the first
auxiliary report are conditionally independent given the hidden word. At
each later step the main letter is kept and the auxiliary report is
degraded, possibly by a channel with zero entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset MeasureTheory StatisticalMechanics
open Recovery.Letter (Sensor)
open Recovery.Layer.Band (domain)
open UniqueCFT.Report (Law)
open Ladder (Level)
open scoped Classical

variable {F B Z C : Type} [Fintype F] [Fintype B] [Fintype Z] [Fintype C] {L : ℕ}

/-- Two independent reports given the word of the cell. -/
def pair (P : Sensor F 0 L) (K : F → Law B) (H : F → Law Z) : Sensor (B × Z) 0 L :=
  coarse P fun w => (K w).pair (H w)

/-- Degrading an auxiliary report keeps every output possible. -/
def aux (H : F → Law Z) (J : Level Z C) (w : F) : Law C where
  mass c := ∑ z, (H w).mass z * J.prob z c
  positive c := by
    obtain ⟨z,hz⟩ := J.reached c
    exact sum_pos' (fun z _ => mul_nonneg ((H w).positive z).le (J.nonneg z c))
      ⟨z,mem_univ z,mul_pos ((H w).positive z) hz⟩
  total := by
    rw [sum_comm]
    simp only [← mul_sum,J.total,mul_one,(H w).total]

/-- Every choice of the cells which report the finer letter. -/
def Masks [Nonempty F] [Nonempty C] [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableSpace C] [MeasurableSingletonClass C] (P : Sensor F 0 L) (Q : Sensor C 0 L) (δ : ℝ) : Prop :=
  ∀ S : Set Site, ∀ n ≥ 4, (mix P Q S).Small n (domain n) δ

/-- The list of degradations of the auxiliary report. The final step forgets it. -/
inductive Trail : ∀ (Z : Type) [Fintype Z] [Nonempty Z] [MeasurableSpace Z] [MeasurableSingletonClass Z], Type 1
  | last {Z : Type} [Fintype Z] [Nonempty Z] [MeasurableSpace Z] [MeasurableSingletonClass Z] : Trail Z
  | next {Z C : Type} [Fintype Z] [Nonempty Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
      [Fintype C] [Nonempty C] [MeasurableSpace C] [MeasurableSingletonClass C]
      (J : Level Z C) (rest : Trail C) : Trail Z

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]

/-- The mixed estimate along the auxiliary reports and at the final step. -/
def Trail.Ready : ∀ {Z : Type} [Fintype Z] [Nonempty Z] [MeasurableSpace Z] [MeasurableSingletonClass Z],
    Trail Z → Sensor F 0 L → (F → Law B) → (F → Law Z) → ℝ → Prop
  | _, _, _, _, _, @Trail.last _ _ _ _ _, P, K, H, δ => Masks (pair P K H) (coarse P K) δ
  | _, _, _, _, _, @Trail.next _ _ _ _ _ _ _ _ _ _ J rest, P, K, H, δ =>
    Masks (pair P K H) (pair P K (aux H J)) δ ∧ rest.Ready P K (aux H J) δ

variable [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Nonempty Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]

/-- Include the initial exchange of the word for the two reports. -/
def Trail.Start (t : Trail Z) (P : Sensor F 0 L) (K : F → Law B) (H : F → Law Z) (δ : ℝ) : Prop :=
  Masks P (pair P K H) δ ∧ t.Ready P K H δ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
