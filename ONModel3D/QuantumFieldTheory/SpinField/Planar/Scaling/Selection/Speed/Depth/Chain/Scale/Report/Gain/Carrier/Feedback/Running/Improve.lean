module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Improve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Running.Recover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass from local representatives to a self-improvement of the distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback

open Finset Filter MeasureTheory NonGaussian Reference
open Meet (PositiveScale)
open Real (log exp)
open Recovery.Letter (Word)
open Variation (shifted)
open Critical Stress Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open UniqueCFT.Report (Law)
open scoped Topology
open Stress.Fixed.Construction.Mesh.Root.Block (width)

universe u

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Local representatives of two calibrated histories, with the common
size prescribed by the detector and the input distance. -/
def LocalData (γ₁ C₀ : ℝ) (k : ℕ)
    (l : Filter ℕ) (w : ℕ → ℝ) (m : ℕ) (D : Detector A X) (p q : ℕ → ℤ → Letters A) : Prop :=
  ∀ B > (0:ℝ), ∀ σ ∈ Set.Ioc (0:ℝ) (3/4), ∀ γ > (0:ℝ),
    ∃ d₀ > (0:ℝ), ∃ D₀ > (0:ℝ), ∃ n₀ a₀ J₀ : ℕ, ∃ B₀ : ℝ, ∀ J ≥ J₀, ∀ B' ≥ B₀, ∀ a : ℕ,
    ∀ L : ℝ, ∀ N : ℕ, ∀ ε > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in Gain.sample l w m L,
      controls D p q (2*J) a σ B' s →
      let x := ‖signal D p q s‖
      let y := price D p q s ^ σ
      (∀ T : ℕ, (T:ℝ) ≤ C₀*(1-log y) →
        ∀ j : ℤ, (j.natAbs:ℝ) ≤ B*(1-log (price D p q s)) →
        ∃ f₁ f₂ : ℕ → ∀ r, Word A r → ℝ,
          Relative.Budget k d₀ D₀ T (shifted p s j) f₁ ∧
          ∃ hf : Relative.Budget k d₀ D₀ T (shifted q s j) f₂,
          Represented hf.homogeneous k n₀ d₀ (y^(-(a₀:ℝ))) T γ₁
            (C*exp (γ*j.natAbs)*(x+y^(3/2:ℝ)))
            (fun i => Relative.variation (shifted p s j i) (shifted q s j i) (f₁ i) (f₂ i))) ∧
      ∀ t : ℤ, t.natAbs ≤ N →
        ‖gap D p q s.1.1 (s.1.2.val+t)-signal D p q s‖ ≤ ε*x+C*y^(3/2:ℝ)

theorem improve_of_available {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ γ₁ C₀ : ℕ → ℝ, (∀ k, 2 ≤ k → 0 < γ₁ k ∧ 0 < C₀ k) ∧
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {m : ℕ} {κ : ℝ} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K) (_ : (0 : Site) ∉ K.cell)
      {ε : ℝ} {l : Filter ℕ} {w : ℕ → ℝ} {q : ℕ → ℤ → Letters A}
      (_ : Gain.Interior.Available ν hc ε l w q) (_ : ε ≤ η) (_ : 0 < m) (_ : 0 < κ)
      (_ : PositiveScale l w)
      {m' : ℕ} (_ : 0 < m') (D : Detector A X)
      {p : ℕ → ℤ → Letters A} {v : Letters A},
      Track l w K v p κ → Track l w K v q κ →
      (∀ k, 2 ≤ k → LocalData (γ₁ k) (C₀ k) k l w m' D p q) → Improve l w m' D p q := by
  obtain ⟨η,hη,hrec⟩ := recover_of_available.{u} hν
  choose! γ₁ hγ₁ C₀ hC₀ hrec using hrec
  refine ⟨η,hη,γ₁,C₀,fun k hk => ⟨hγ₁ k hk,hC₀ k hk⟩,?_⟩
  intro A _ _ _ _ X _ _ m κ K hc ho ε l w q u hε hm hκ hw m' hm' D p v hp hq hloc k hk B hB σ hσ γ hγ
  obtain ⟨d₀,hd₀,D₀,hD₀,n₀,a₀,J₀,B₀,hloc⟩ := hloc k hk B hB σ hσ γ hγ
  let J := max J₀ (2*k)
  let B₁ := max (max B (C₀ k)) (B₀/2)
  have hB₁ : 0 < B₁ := hB.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨2*J,by have : 2*k ≤ J := le_max_right _ _; omega,2*B₁,by positivity,?_⟩
  intro a' _
  obtain ⟨C₁,hC₁,b,hrec⟩ := hrec k hk κ hκ m d₀ hd₀ D₀ hD₀ n₀ a₀ J a' (le_max_right _ _)
  refine ⟨max b 4,le_max_right _ _,?_⟩
  intro Z N ε' hε'
  obtain ⟨C₂,hC₂,hloc⟩ := hloc J (le_max_left _ _) (2*B₁)
    (by linarith only [le_max_right (max B (C₀ k)) (B₀/2)]) a' Z N ε' hε'
  have hpq := price_scale hp hq hw D m' Z
  refine ⟨C₁*(C₂+1)+C₂,by positivity,?_⟩
  filter_upwards [hloc,hpq.pos,hpq.zero.eventually_le_const one_pos,
    hrec hc ho u hε hm hw hm' D Z hp hq hσ.1 (hσ.2.trans (by norm_num))
      ((le_max_right _ _).trans (le_max_left _ _))] with s hloc hx hx' hrec hcontrol
  intro x y
  obtain ⟨hrep,hshift⟩ := hloc hcontrol
  obtain ⟨T,_,hT,hrec⟩ := hrec hcontrol
  have hy : 0 < y := Real.rpow_pos_of_pos hx _
  have hy₁ : y ≤ 1 := Real.rpow_le_one hx.le hx' hσ.1.le
  have hx₀ : 0 ≤ x := norm_nonneg _
  have hL : 0 ≤ 1-log (price D p q s) := by linarith only [Real.log_nonpos hx.le hx']
  constructor
  · intro j hj
    obtain ⟨f₁,f₂,hf₁,hf₂,hrep⟩ := hrep T hT j hj
    let E := exp (γ*j.natAbs)
    have hE : 1 ≤ E := Real.one_le_exp (by positivity)
    let U := C₂*E*(x+y^(3/2:ℝ))
    have hU : 0 ≤ U := by unfold U; positivity
    have hh := hrec j (hj.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) hL)) f₁ f₂ hf₁ hf₂ U hU hrep
    refine (distance_antitone k (le_max_left _ _) _ _).trans (hh.trans ?_)
    have hpow : y^(7/4:ℝ) ≤ E*(x+y^(3/2:ℝ)) := by
      refine (Real.rpow_le_rpow_of_exponent_ge hy hy₁ (by norm_num)).trans
        ((le_add_of_nonneg_left hx₀).trans (le_mul_of_one_le_left (by positivity) hE))
    calc
      _ ≤ C₁*(U+E*(x+y^(3/2:ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hpow) hC₁.le
      _ = C₁*(C₂+1)*E*(x+y^(3/2:ℝ)) := by unfold U; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hC₂.le) (zero_le_one.trans hE)) (by positivity)
  · intro n hn
    refine (hshift n hn).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity)))
    exact le_add_of_nonneg_left (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback
end
