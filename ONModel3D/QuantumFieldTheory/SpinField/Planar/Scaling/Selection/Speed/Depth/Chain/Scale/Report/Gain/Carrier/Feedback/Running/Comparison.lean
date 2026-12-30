module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Running.Improve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A comparison uses one fixed pair of potential families. The
window is measured on the input scale so its moment requirements
can be fixed before choosing the interpolation exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback

open Filter Finset MeasureTheory Reference
open Recovery.Letter (Word)
open Variation (shifted)
open Real (exp log)
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {m k : ℕ} {D : Detector A X} {p q : ℕ → ℤ → Letters A}
    {F G : ℕ → ℤ → ∀ r, Word A r → ℝ} {γ₁ C₀ : ℝ}

def stageLayers (F : ℕ → ℤ → ∀ r, Word A r → ℝ) {L : ℝ} (s : Test w L) (j : ℤ) (i : ℕ) :=
  F s.1.1 (s.1.2.val + j + i)

def Comparison (γ₁ C₀ : ℝ) (k : ℕ) (l : Filter ℕ) (w : ℕ → ℝ) (m : ℕ)
    (D : Detector A X) (p q : ℕ → ℤ → Letters A) (F G : ℕ → ℤ → ∀ r, Word A r → ℝ) : Prop :=
  ∀ B > (0:ℝ), ∀ γ > (0:ℝ),
    ∃ d₀ > (0:ℝ), ∃ D₀ > (0:ℝ), ∃ a₀ J₀ : ℕ, ∃ B₀ : ℝ,
    ∀ σ ∈ Set.Ioc (0:ℝ) (3/4), ∀ J ≥ J₀, ∀ B' ≥ B₀, ∀ a : ℕ,
    ∀ L : ℝ, ∀ N : ℕ, ∀ ε > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in Gain.sample l w m L,
      controls D p q (2*J) a σ B' s →
      let x := ‖signal D p q s‖
      let y := price D p q s ^ σ
      (∀ T : ℕ, (T:ℝ) ≤ max C₀ 1*(1-log y) →
        ∀ j : ℤ, (j.natAbs:ℝ) ≤ B*(1-log y) →
        let f := stageLayers F s j
        let g := stageLayers G s j
        Relative.Budget k d₀ D₀ T (shifted p s j) f ∧
        ∃ hg : Relative.Budget k d₀ D₀ T (shifted q s j) g,
          Represented hg.homogeneous k 27 d₀ (y^(-(a₀:ℝ))) T γ₁
            (C*exp (γ*j.natAbs)*(x+y^(3/2:ℝ)))
            (fun i => Relative.variation (shifted p s j i) (shifted q s j i) (f i) (g i))) ∧
      ∀ t : ℤ, t.natAbs ≤ N →
        ‖gap D p q s.1.1 (s.1.2.val+t)-signal D p q s‖ ≤ ε*x+C*y^(3/2:ℝ)

theorem Comparison.localData (h : Comparison γ₁ C₀ k l w m D p q F G)
    (hp : ∀ L, Meet.PositiveScale (Gain.sample l w m L) (price D p q)) :
    LocalData γ₁ C₀ k l w m D p q := by
  intro B hB σ hσ γ hγ
  obtain ⟨d₀,hd₀,D₀,hD₀,a₀,J₀,B₀,h⟩ := h (B/σ) (div_pos hB hσ.1) γ hγ
  refine ⟨d₀,hd₀,D₀,hD₀,27,a₀,J₀,B₀,?_⟩
  intro J hJ B' hB' a L N ε hε
  obtain ⟨C,hC,h⟩ := h σ hσ J hJ B' hB' a L N ε hε
  refine ⟨C,hC,?_⟩
  filter_upwards [h,(hp L).pos,(hp L).zero.eventually_le_const one_pos]
    with s hs hx hx' hcontrol
  intro x y
  obtain ⟨hrep,hgap⟩ := hs hcontrol
  refine ⟨?_,hgap⟩
  have hy : y ≤ 1 := Real.rpow_le_one hx.le hx' hσ.1.le
  have hlog : 0 ≤ 1-log y := by
    linarith only [Real.log_nonpos (Real.rpow_pos_of_pos hx σ).le hy]
  intro T hT j hj
  have hw : B*(1-log (price D p q s)) ≤ B/σ*(1-log y) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hσ.1,mul_assoc]
    change B*((1-log (price D p q s))*σ) ≤ B*(1-log (price D p q s ^ σ))
    rw [Real.log_rpow hx]
    exact mul_le_mul_of_nonneg_left (by linarith only [hσ.2]) hB.le
  exact ⟨_,_,hrep T (hT.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog)) j
    (hj.trans hw)⟩

def NearBound (l : Filter ℕ) (w : ℕ → ℝ) (m : ℕ) (p q : ℕ → ℤ → Letters A)
    (F G : ℕ → ℤ → ∀ r, Word A r → ℝ) : Prop :=
  ∃ κ ∈ Set.Ioc (0:ℝ) 1, ∃ c > (0:ℝ), ∃ b : ℕ,
    ∀ B > (0:ℝ), ∀ a : ℕ, 4 ≤ a → ∃ C ≥ (1:ℝ), ∀ L : ℝ,
    ∀ᶠ s in Gain.sample l w m L, near p q a C s →
    ∀ j : ℤ, (j.natAbs:ℝ) ≤ B*(1-log s.2) →
      let d := (Real.sqrt s.2)^κ
      let n := s.1.1
      let i := s.1.2.val + j
      let v := Relative.variation (p n i) (q n i) (F n i) (G n i)
      ∃ u : ∀ r, Word A r → ℝ,
        Decays (q n i) 2 c (d^(-(b:ℝ))) v ∧ Decays (q n i) 2 c (d^(-(b:ℝ))) u ∧
        (∀ h : Homogeneous (q n i), Modulo h 1 27 c (d^(-(b:ℝ))) v u) ∧
        ‖summed (q n i) u‖ ≤ C*d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback
end
