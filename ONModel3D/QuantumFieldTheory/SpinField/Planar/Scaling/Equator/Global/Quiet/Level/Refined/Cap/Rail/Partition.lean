module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Parity.Empty
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Each measured addition costs at most a polynomial in the
logarithm of the preparation norm. Telescope over a fixed partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rail

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Refined.Blend (Growth)
open Refined.Cell (tile algebra pack)
open Refined.Transverse (Circles pack_single)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω x : H} {P Q R X L : VonNeumannAlgebra H} {W : Set ℂ → VonNeumannAlgebra H}
    {ι : Type} [DecidableEq ι] {M : Finset ι → VonNeumannAlgebra H}
    {A N S : Set ℂ} {D : ι → Set ℂ} {p c : ℂ} {r b d : ℝ}

def Budget (L : VonNeumannAlgebra H) (Ω : H) (X P : VonNeumannAlgebra H) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 1 ≤ s → ∀ Y ∈ L.commutant, ‖Y‖ ≤ Real.exp s →
    ‖Y Ω‖ = 1 → FiniteInfo (Y Ω) X P → mutualInfo (Y Ω) X P ≤ C * s^30



theorem partition (m : Valuation.Partition M) (ha : Approximable X)
    (hx : ∀ U, Apart X (M U))
    (h : ∀ (U : Finset ι) (i : ι), i ∉ U →
      ∃ C : ℝ, 0 ≤ C ∧ Growth L Ω (M U) X (M {i}) C 30)
    (S : Finset ι) : Budget L Ω X (M S) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0,le_rfl,fun s _ Y _ _ hy hi => ?_⟩
    rw [mutual_swap hy (hx _),Parity.empty_information hy (m.matrix ∅)
      (m.local_comm (Finset.disjoint_empty_left _)) (hx _).symm (hi.swap hy (hx _)),zero_mul]
  | @insert i U hu ih =>
    obtain ⟨C,hC,hg⟩ := h U i hu
    obtain ⟨B,hB,hb⟩ := ih
    refine ⟨B+C,by positivity,fun s hs Y hY hn hy hi => ?_⟩
    have ht : Form.Triple (M U) X (M {i}) :=
      ⟨m.matrix _,ha,m.matrix _,(hx _).symm,m.local_comm (Finset.disjoint_singleton_right.mpr hu),hx _⟩
    rw [← Finset.union_singleton,m.union] at hi ⊢
    have h₁ := hb s hs Y hY hn hy (hi.mono hy le_rfl (le_join_left ..))
    have h₂ := (Parity.difference hy ht hi).2
    have h₃ := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hg s hs Y hY hn hy)
    rw [ENNReal.toReal_ofReal (by positivity)] at h₃
    unfold Parity.delta at h₂
    linarith only [h₁,h₂,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rail
end
