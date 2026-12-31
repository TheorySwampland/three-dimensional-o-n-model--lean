module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Retarget

/-! Sample the microscopic letters first, then one complete private atom
at each parent. Every later atom uses the corrected law of that parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (child)
open Growth.Private (Volume)
open Joining.Shield.Frontier (Ordered)
open scoped Classical Topology

variable {B U : Type} [Fintype B] [Fintype U] {m i N : ℕ}

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Layout m}

open StatisticalMechanics NonGaussian

structure Rows (L : Layout m) (B : Type) [Fintype B] where
  sensor : ↥L.leaf → ↥(box m) → Pattern 2 L.region → Law B
  measurable : ∀ z d y, Measurable fun η => (sensor z d η).mass y
  rule : ℕ → Site → Word B m → Law B

namespace Rows

variable (r : Rows L B) (t : Balance.Track B ρ J b G)

def draw : ℕ → Site → L.State B U → Law U
  | 0, z, x => J (L.input x z)
  | i+1, z, x => History.retarget t (r.rule i z) (L.word b i x z)

def kernel : ∀ j, Pattern 2 L.region → L.State B U → Law (L.letter B U j)
  | .inl (z,d), η, _ => r.sensor z d η
  | .inr z, _, x => show Law U from r.draw t z.val.1 z.val.2 x

omit [MeasurableSpace B] [MeasurableSingletonClass B] [MeasurableSpace U]
    [MeasurableSingletonClass U] [Fintype B] [Fintype U] [Nonempty U] in
theorem input_eq {x y : L.State B U}
    (h : ∀ j, L.level j < 1 → x j = y j) : L.input x = L.input y := by
  funext z
  by_cases hz : z ∈ L.leaf
  · rw [L.input_eq x hz,L.input_eq y hz]
    exact funext fun d => h (.inl (⟨z,hz⟩,d)) (Nat.zero_lt_succ _)
  simp [Layout.input,hz]

omit [MeasurableSpace B] [MeasurableSingletonClass B] [MeasurableSpace U]
    [MeasurableSingletonClass U] [Fintype B] [Fintype U] [Nonempty B] in
theorem atom_eq {x y : L.State B U}
    (h : ∀ j, L.level j < i+2 → x j = y j) : L.atom i x = L.atom i y := by
  funext z
  by_cases hz : (i,z) ∈ L.nodes
  · rw [L.atom_eq x hz,L.atom_eq y hz]
    exact h (.inr ⟨(i,z),hz⟩) (Nat.lt_succ_self _)
  simp [Layout.atom,hz]

def book : Ordered L.Index (L.letter B U) (Pattern 2 L.region) where
  level := L.level
  kernel := r.kernel t
  earlier := by
    rintro (⟨z,d⟩|⟨⟨_|i,z⟩,hz⟩) η x y h
    · rfl
    · change J (L.input x z) = J (L.input y z)
      rw [input_eq h]
    change History.retarget t (r.rule i z) (L.word b i x z) =
      History.retarget t (r.rule i z) (L.word b i y z)
    unfold Layout.word
    rw [atom_eq (i := i) h]

theorem rows : ∀ j w, Measurable fun η => ((r.book t).kernel j η w).mass (w j) := by
  rintro (⟨z,d⟩|z) w
  · exact r.measurable z d _
  change Measurable (fun _ : Pattern 2 L.region => (r.draw t z.val.1 z.val.2 w).mass (w (.inr z)))
  exact measurable_const

end Rows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
