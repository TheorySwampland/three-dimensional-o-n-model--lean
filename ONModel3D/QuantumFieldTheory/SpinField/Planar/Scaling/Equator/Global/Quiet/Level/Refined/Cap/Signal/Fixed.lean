module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Atom
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform control of a signed combination on a fixed mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Signal

open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
open Refined.Blend (Growth fee)
open Refined.Valuation (Cut observed)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open scoped InnerProductSpace ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω x : H} {U : Motion H} {F : H → ℝ} {L : VonNeumannAlgebra H}
    {ι : Type} [DecidableEq ι] [Fintype ι] {M : Finset ι → VonNeumannAlgebra H}
    {S N A B : Finset ι} {f : Finset ι → ℝ} {test : ι → ι → Prop} {C : ℝ}

open Set Metric
variable {W : Set ℂ → VonNeumannAlgebra H} {V E T : Set ℂ} {d κ a : ℝ}
    {D : ι → Set ℂ} {i j : Finset ι} {Z : Finset (Finset ι)}
    {l : Finset (Finset ι) → ℝ}

variable [TopologicalSpace.SeparableSpace H]

theorem fixed (u : Cyclic L Ω) (v : Cyclic L.commutant Ω)
    (hf : U Ω = Ω) (hl : conjugate U L = L) (hm : ∀ E, conjugate U (W E) = W E)
    (g : Read.Dyadic.Detects W Ω) (ht : W T ≤ L)
    (ha : ∀ c ∈ T, W (ball c (2*(a/8))) ≤ L)
    (w : Window.Measurement W x Ω κ a E T D l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {β : Type} [Fintype β] {x z : β → H} (c : β → ℝ),
      (∀ i, Quarter.Pairs u v (x i) (z i) 1) → (∀ i, ‖x i‖ = 1) →
      ∀ f : β → Finset (Finset ι) → ℝ, (∀ i, Window.Measurement W (x i) Ω κ a E T D (f i)) →
        |∑ i, c i * Window.read κ a E D (f i)| ≤ C * ‖Scalar.center Ω U (total c z)‖ := by
  classical
  let J := {z : Finset (Finset ι) × Finset ι × Finset ι //
    Cut (wide κ a D) (· ⊆ index (envelope κ) D T) z.1 {z.2.1} {z.2.2}}
  have hJ (j : J) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {β : Type} [Fintype β] {x z : β → H} (c : β → ℝ),
      (∀ i, Quarter.Pairs u v (x i) (z i) 1) → (∀ i, ‖x i‖ = 1) →
      ∀ f : β → Finset (Finset ι) → ℝ, (∀ i, Restricted (algebra W (envelope κ) D) (x i) Ω (wide κ a D)
        (index (envelope κ) D T) (f i)) →
        |Valuation.four (mix c f) j.val.1 {j.val.2.1} {j.val.2.2}| ≤ C * ‖Scalar.center Ω U (total c z)‖ := by
    obtain ⟨C,hC,hg⟩ := Plate.growth w.chart (Circles.ball 0 (Cell.chart_pos w.ratio))
      w.circles w.belt (div_pos w.step (by norm_num)) w.tiles g ha j.property
    refine atom w.tested.base u v hf hl (fun _ => hm _) ?_ j.property ?_ hg hC
    · rwa [w.belt.algebra_eq w.chart]
    exact Finset.disjoint_singleton.mpr
      (j.property.apart _ (Finset.mem_singleton_self _) _ (Finset.mem_singleton_self _)).1
  let C := ∑ z : J, (hJ z).choose
  have hC : 0 ≤ C := Finset.sum_nonneg fun z _ => (hJ z).choose_spec.1
  refine ⟨Plate.price (sheets κ a D) * C,mul_nonneg (Plate.price_nonneg _) hC,?_⟩
  intro β inst x z c hp hx f m
  unfold Window.read
  rw [← scaled]
  rw [mul_assoc]
  have hd : Valuation.Separation (wide κ a D) (fun _ _ => False) :=
    ⟨fun h => h.1,fun h => Cell.apart.flip h,fun h => h.elim,fun h => h.elim⟩
  refine Plate.edge hd (mul_nonneg hC (norm_nonneg _)) ?_ w.far (support c fun i => (m i).support) _
  intro Z i j h
  let k : J := ⟨(Z,i,j),h⟩
  have hz : (hJ k).choose ≤ C := Finset.single_le_sum
    (f := fun z : J => (hJ z).choose) (fun z _ => (hJ z).choose_spec.1) (Finset.mem_univ k)
  exact ((hJ k).choose_spec.2 c hp hx f (fun i => (m i).tested)).trans
    (mul_le_mul_of_nonneg_right hz (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Signal
end
