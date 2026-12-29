module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private.Estimate

/-! The signed derivative of the coarse output is localized in
the parent cell. Normalization of each conditional probability
preserves zero total signed mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private

open StatisticalMechanics Recovery.Letter
open Recovery.Layer.Band.Tree (combine child)
open Stress.Fixed (shift_dependsOn)
open Stress.Fixed.Construction.Mesh.Root.Block (center)
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

def output {A : Type} [Fintype A] {l : ℕ} (m : ℕ) (K : Site → Word A m → Law A)
    (P : Sensor A 0 l) (V : Ω → A → ℝ) (σ : Ω) (a : A) : ℝ :=
  differential (Noise.laws P m 0 σ) (rows l m V σ) (fun y => (K 0 y).mass a)

theorem output_continuous {A : Type} [Fintype A] {l m : ℕ} (K : Site → Word A m → Law A)
    {P : Sensor A 0 l} {V : Ω → A → ℝ}
    (hP : ∀ i a, Continuous (fun σ => (P.read σ i).mass a))
    (hV : ∀ a, Continuous (fun σ => V σ a)) (a : A) :
    Continuous (fun σ => output m K P V σ a) :=
  differential_continuous (fun σ => Noise.laws P m 0 σ) (rows l m V) (fun y => (K 0 y).mass a)
    (fun i b => hP (child m 0 i) b) (rows_continuous hV)

theorem output_zero {A : Type} [Fintype A] {l m : ℕ} (K : Site → Word A m → Law A)
    (P : Sensor A 0 l) {V : Ω → A → ℝ} (hV : ∀ σ, ∑ a, V σ a = 0) (σ : Ω) :
    ∑ a, output m K P V σ a = 0 := by
  simp only [output,differential]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,← Law.mean_sum,Law.total,Law.mean_const,mul_one]
  exact rows_zero hV σ i

theorem output_support {A : Type} [Fintype A] {l m : ℕ} (K : Site → Word A m → Law A)
    (P : Sensor A 0 l) {V : Ω → A → ℝ}
    (hV : ∀ a, DependsOn (fun σ => V σ a) (box l : Set Site)) (a : A) :
    DependsOn (fun σ => output m K P V σ a) (box (combine m l) : Set Site) := by
  intro σ τ hστ
  have hrows : rows l m V σ = rows l m V τ := by
    funext i b
    exact (shift_dependsOn (hV b) (center 0 l i.val)) (fun x hx => hστ x (cell_inside i.property hx))
  have hlaws : Noise.laws P m 0 σ = Noise.laws P m 0 τ := by
    funext i
    ext b
    rw [Noise.laws,Noise.laws,show child m 0 i = i.val by simp [child]]
    exact P.support i.val b (fun x hx => hστ x (cell_inside i.property hx))
  simp only [output,hrows,hlaws]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private
end
