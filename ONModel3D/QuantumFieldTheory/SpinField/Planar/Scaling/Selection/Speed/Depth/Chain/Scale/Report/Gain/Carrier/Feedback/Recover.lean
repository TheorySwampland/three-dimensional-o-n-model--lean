module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A small local representative of the potential difference controls
the strong distance of two moving reports. The remaining error is
the fixed superlinear power of the input distance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback

open Finset Filter MeasureTheory NonGaussian Reference
open Meet (PositiveScale)
open Real (log exp conjExponent)
open Recovery.Letter (Word)
open Variation (shifted)
open Critical Stress Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open UniqueCFT.Report (Law)
open scoped Topology

private theorem height {k : ℕ} (hk : 2 ≤ k) : 3 ≤ ((3*k:ℕ):ℝ)*(conjExponent (k:ℝ)-1) := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : 0 < (k:ℝ)-1 := by linarith
  unfold conjExponent
  rw [show (k:ℝ)/(k-1)-1 = 1/(k-1) by field_simp; ring,mul_one_div,le_div_iff₀ h₁]
  push_cast
  linarith

universe u

theorem recover {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∀ k : ℕ, 2 ≤ k → ∃ γ > (0:ℝ), ∃ C₀ > (0:ℝ), ∀ κ : ℝ, 0 < κ → ∀ m : ℕ,
    ∀ d₀ > (0:ℝ), ∀ D₀ > (0:ℝ), ∀ n₀ a₀ J a : ℕ, 2*k ≤ J → ∃ C > (0:ℝ), ∃ b : ℕ,
    ∀ {S : LatticeFamily}
      {A I : Type} [Fintype A] [Fintype I] [MeasurableSpace A] [MeasurableSingletonClass A]
      {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {q₀ r : ℕ} {ψ : RealTest} {f : Piece.Row q₀ r → RealTest}
      {R : Tag.Vector (Piece.Row q₀ r) → Law A} {e : Tag.Gain}
      {ε d δ τ freq z t : ℝ} {g : I → RealTest}
      {hS : IsRawField S} {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
      {l : Filter ℕ} {w : ℕ → ℝ}
      (_ : Rule hν hS h hψ freq δ τ g m z t) (_ : ε ≤ η) (_ : 0 < m) (L h₀ : ℕ)
      (_ : PositiveScale l w) (_ : Reserve l w) (_ : l ≤ atTop)
      (_ : ∀ᶠ n in l, accepted ν g m z t L n)
      {m' : ℕ} (_ : 0 < m') (D : Detector (A × Tag.Bits) X)
      {p : ℕ → ℤ → Letters (A × Tag.Bits)} {v : Letters (A × Tag.Bits)}
      {σ B : ℝ} (Z : ℝ),
      let K := Tagged.Omit.channel ψ f R e freq g m z t
      let q := fun n : ℕ => Report.layers (letters hν S h ψ freq g m z t L) (n + h₀)
      Track l w K v p κ → Track l w K v q κ → 0 < σ → σ ≤ 1 → C₀ ≤ B →
      ∀ᶠ x in Gain.sample l w m' Z, controls D p q (2*J) a σ (2*B) x →
        let y := price D p q x ^ σ
        ∃ T : ℕ, 0 < T ∧ (T:ℝ) ≤ C₀ * (1-log y) ∧
        ∀ j : ℤ, (j.natAbs:ℝ) ≤ B * (1-log (price D p q x)) →
        ∀ f₁ f₂ : ℕ → ∀ r, Word (A × Tag.Bits) r → ℝ,
          Relative.Supplied ν η k d₀ D₀ T (shifted p x j) f₁ →
          ∀ hf : Relative.Supplied ν η k d₀ D₀ T (shifted q x j) f₂,
        ∀ U : ℝ, 0 ≤ U →
          Represented hf.homogeneous k n₀ d₀ (y^(-(a₀:ℝ))) T γ U
            (fun i => Relative.variation (shifted p x j i) (shifted q x j i) (f₁ i) (f₂ i)) →
          strong k b p q x.1.1 (x.1.2.val+j) ≤ C*(U+y^(7/4:ℝ)) := by
  obtain ⟨η₁,hη₁,hmove⟩ := Relative.moving.{u} hν
  obtain ⟨η₂,hη₂,L₀,htest⟩ := tested hν
  refine ⟨min η₁ η₂,lt_min hη₁ hη₂,?_⟩
  intro k hk
  obtain ⟨γ,hγ,htest⟩ := htest k hk
  obtain ⟨C₀,hC₀,hmove⟩ := hmove (3*k)
  refine ⟨γ,hγ,C₀,hC₀,?_⟩
  intro κ hκ m d₀ hd₀ D₀ hD₀ n₀ a₀ J a hJ
  obtain ⟨C₁,hC₁,H₁,_,htest⟩ := htest d₀ hd₀ m n₀ (3*k) a₀ C₀ hC₀
  obtain ⟨H₂,hH₂,hmove⟩ := hmove κ hκ m k hk d₀ hd₀ D₀ hD₀
  obtain ⟨C₂,hC₂,b,hmove⟩ := hmove (max H₁ H₂) (le_max_right _ _) J a hJ
  refine ⟨2*C₁+C₂,by positivity,max b 4,?_⟩
  intro S A I _ _ _ _ X _ _ q₀ r ψ f R e ε d δ τ freq z t g hS h hψ l w
    u hε hm L n₁ hw hr hl ha m' hm' D p v σ B Z K q hp hq hσ hσ' hB
  let _ : Nonempty A := (R 0).nonempty
  have hpq := price_scale hp hq hw D m' Z
  filter_upwards [hpq.pos,hpq.zero.eventually_le_const one_pos,
    Gain.Interior.along u hm L n₁ L₀ hw hr hl ha hm' D Z (hC₀.trans_le hB) (2*J) a σ hp hq,
    hmove u (hε.trans (min_le_left _ _)) hm L n₁ hw hr hl ha hm' D Z hp hq
      (by omega) (height hk) hσ hσ' hB]
    with x hx hx' hinterval hmove hcontrol
  intro y
  obtain ⟨T,hT,hT',s,hs,_,hs₁,_,hall⟩ := hmove hcontrol
  refine ⟨T,hT,hT',?_⟩
  have hy : 0 < y := Real.rpow_pos_of_pos hx _
  have hy₁ : y ≤ 1 := Real.rpow_le_one hx.le hx' hσ.le
  have hlog := Real.log_nonpos hx.le hx'
  have hy' : 1-log y ≤ 1-log (price D p q x) := by
    rw [show y = price D p q x ^ σ from rfl,Real.log_rpow hx]
    linarith only [mul_le_mul_of_nonpos_right hσ' hlog]
  have hT₀ : (T:ℝ) ≤ B * (1-log (price D p q x)) :=
    hT'.trans ((mul_le_mul_of_nonneg_left hy' hC₀.le).trans
      (mul_le_mul_of_nonneg_right hB (by linarith only [hlog])))
  intro j hj f₁ f₂ hf₁ hf₂ U hU hrep
  have hI := hinterval hcontrol j hj T hT₀
  have hbound := htest Tagged.Omit.interior hκ hI Tagged.Omit.omitted hm
    (hε.trans (min_le_right _ _)) hy hy₁ hT' s hs
    (fun N => (mul_le_mul_of_nonneg_right (le_max_left _ _) (by
      linarith only [Real.log_nonpos hy.le hy₁,Nat.cast_nonneg (α := ℝ) N])).trans (hs₁ N))
    hf₂.homogeneous hU hrep
  have hfinal := hall j hj f₁ f₂ (hf₁.mono (min_le_left _ _)) (hf₂.mono (min_le_left _ _)) 4
    (C₁*(U+y^2)) (by positivity) hbound
  refine hfinal.trans ?_
  have hpow : y^2 ≤ y^(7/4:ℝ) := by
    rw [← Real.rpow_ofNat y 2]
    exact Real.rpow_le_rpow_of_exponent_ge hy hy₁ (by norm_num)
  have hz : 0 ≤ y^(7/4:ℝ) := by positivity
  have h₁ := mul_le_mul_of_nonneg_left hpow hC₁.le
  have h₂ := mul_nonneg hC₁.le hU
  have h₃ := mul_nonneg hC₂.le hU
  have h₄ := mul_nonneg hC₁.le hz
  linarith only [h₁,h₂,h₃,h₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback
