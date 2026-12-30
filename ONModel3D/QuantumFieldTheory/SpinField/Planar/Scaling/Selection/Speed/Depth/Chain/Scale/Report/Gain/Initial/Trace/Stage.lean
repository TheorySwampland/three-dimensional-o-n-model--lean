module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Comparison
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Wash.Stage

/-! One mixed comparison. The additive stationary separation error is charged to the error of the annulus. Both laws then obey the same numerical washing step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Critical Finset Filter MeasureTheory NonGaussian Reference StatisticalMechanics Meet
open Meet.Reading (project record)
open Recovery.Letter (Sensor Word)
open Reflect.Readout (Reads Separated Represents flag)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

def Admissible {A : Type} [Fintype A] [MeasurableSpace A] (ν : ProbabilityMeasure Ω) (e : A ≃ A)
    (d y : ℝ) (M : ℕ) (p : Letters A) :=
  ReadLimit ν e p ∨ (Inversion e p ∧ Separated p d (y/2) (5*(M:ℝ)))

theorem Admissible.flip {A : Type} [Fintype A] [MeasurableSpace A]
    {ν : ProbabilityMeasure Ω} {e : A ≃ A} {p : Letters A} {d y : ℝ} {M : ℕ}
    (h : Admissible ν e d y M p) (hν : IsFreeBoundaryState betaChi ν) : Inversion e p := by
  rcases h with h|h
  · exact fun {_} v => h.flip hν v
  exact h.1

set_option maxHeartbeats 650000 in
theorem wash_stage : ∃ γ : ℝ, 2 < γ ∧ γ < 3 ∧ ∀ y v : ℝ, 0 < y → (γ-2)*y ≤ 1 →
    v ≤ (γ-2)*y/20 → ∀ (C : ℝ) (J M : ℕ), 1 ≤ C → 1 ≤ M → ∃ δ > (0:ℝ), δ ≤ 1 ∧
      ∀ ν : ProbabilityMeasure Ω, IsFreeBoundaryState betaChi ν →
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] (e : A ≃ A)
        (p q : Letters A) (d : ℝ), Admissible ν e d y M p → Admissible ν e d y M q →
      0 < d → d ≤ δ → ∀ τ ε : ℝ, 0 ≤ τ → 0 ≤ ε → τ+2*ε ≤ (γ-2)*y/100 →
      ∀ n r R : ℕ, 1 ≤ n → n ≤ r → (2*(n:ℝ)+1)^3 ≤ C*(1-Real.log d)^J → d^(-y) ≤ 2*(r:ℝ)+1 →
      ∀ (O : Set (Word A R)) (s E W : ℝ), Thin p q r R O s E → s ≤ d^τ/2 → E ≤ C*d^(5*(M:ℝ)) →
        0 ≤ W → chance p (box R) O ≤ d^(1/2:ℝ) → chance q (box R) O ≤ d^(1/2:ℝ) →
        (chance p (box R) O + chance q (box R) O)/2 ≤
          C*d^(-(2*y+v+2*(τ+ε)+2*ε))*W + d^(4*(M:ℝ)) →
        badMass (record p q (box n)) (d^τ) ≤ d^((γ-2)*y/4)*W + d^(3*(M:ℝ)) := by
  obtain ⟨γ,hγ,hγ',h⟩ := read_correlation
  refine ⟨γ,hγ,hγ',?_⟩
  intro y v hy hb₁ hv C J M hC hM
  let b := (γ-2)*y
  have hb : 0 < b := mul_pos (by linarith only [hγ]) hy
  obtain ⟨k,hk⟩ := exists_nat_ge (80*(M:ℝ)/b)
  let j := max 2 k
  have hj : 2 ≤ j := le_max_left _ _
  have hj₀ : (0:ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hjk : 80*(M:ℝ)/b ≤ j := hk.trans (Nat.cast_le.mpr (le_max_right _ _))
  obtain ⟨K,hK,hc⟩ := h j hj
  let D := 4*C+K
  have hC₀ := zero_lt_one.trans_le hC
  have hK₀ := zero_lt_one.trans_le hK
  have hCD : 2*C+2 ≤ D := by unfold D; linarith only [hC,hK]
  have hKD : K ≤ D := by unfold D; linarith only [hC₀]
  have hCD' : C ≤ D := by linarith only [hCD,hC₀]
  obtain ⟨δ,hδ,hw⟩ := wash_step (β := γ) (y := y) (v := v) (b := b) (α := 1/(j:ℝ)) (C := D) (J := J)
    (M := M) hy.le rfl hb hb₁ hv (hC.trans hCD') hM (by positivity)
    ((div_le_one hj₀).mpr (by exact_mod_cast (one_le_two.trans hj))) (by
      rw [mul_one_div,div_le_iff₀ hj₀]
      rw [div_le_iff₀ hb] at hjk
      linarith only [hjk])
  obtain ⟨s₀,hs₀,hs₁,hs₂⟩ := absorb_log (3*C) J (show 0 < y/2 by positivity)
  refine ⟨min δ s₀,lt_min hδ hs₀,(min_le_right _ _).trans hs₁,?_⟩
  intro ν hν A _ _ _ e p q d hp hq hd hdδ τ ε hτ hε hτε n r R hn hnr hlog hr O s E W hthin hs hE hW
    hop hoq harea
  have hd₁ := (hdδ.trans (min_le_right _ _)).trans hs₁
  have ht : 0 < d^τ := Real.rpow_pos_of_pos hd τ
  have ht₁ : d^τ ≤ 1 := Real.rpow_le_one hd.le hd₁ hτ
  have hl : 0 ≤ 1-Real.log d := by linarith only [Real.log_nonpos hd.le hd₁]
  have hnR : box n ⊆ box r := Critical.Cut.box_subset hnr
  let u := (2*(n:ℝ)+1)^3
  have hu : 0 ≤ u := by positivity
  let B := badMass (record p q (box n)) (d^τ)
  let X (p q : Letters A) := {y | project (hnR.trans hthin.inside) y ∈ tilted p q (box n) (d^τ)}
  have hgap := stationary_radius hd hn hnr hlog hr (hs₂ d hd (hdδ.trans (min_le_right _ _)))
  have hcor (w : Letters A) (hv : Admissible ν e d y M w) (a b : Letters A)
      (ha : Admissible ν e d y M a) (hb : Admissible ν e d y M b) :
      chance w (box R) (X a b ∩ O) - d^(5*(M:ℝ)) ≤ 2*chance w (box n) (tilted a b (box n) (d^τ)) *
        chance w (box R) O + D*u*d^(γ*y)*chance w (box R) O^(1-1/(j:ℝ)) := by
    rcases hv with hv|⟨_,hv⟩
    · refine (sub_le_self _ (Real.rpow_nonneg hd.le _)).trans ?_
      refine (hc ν hν w e hv n r R hn hnr (hnR.trans hthin.inside) _
        (tilted_flip (ha.flip hν) (hb.flip hν) _) O hthin.ring).trans (add_le_add le_rfl ?_)
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (chance_nonneg w O) _)
      refine (mul_le_mul_of_nonneg_left (ratio_power (by linarith only [hγ]) hγ'.le hd hr)
        hK₀.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKD hu)
        (Real.rpow_nonneg hd.le _)
    refine (sub_le_iff_le_add.mpr
      (stationary_correlation hv hgap (hnR.trans hthin.inside) _ O hthin.ring)).trans ?_
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg
      (mul_nonneg (hK₀.le.trans hKD) hu) (Real.rpow_nonneg hd.le _))
      (Real.rpow_nonneg (chance_nonneg w O) _))
  have h₁ := hthin.cost hnR ht ht₁ hs
  have h₂ := hthin.symm.cost hnR ht ht₁ hs
  have h₃ := badMass_sides p q (box n) (d^τ)
  have h₄ := tilted_le p q (box n) (d^τ)
  have h₅ := tilted_le q p (box n) (d^τ)
  rw [badMass_symm] at h₅
  have hB : 0 ≤ B := le_trans (div_nonneg (add_nonneg (chance_nonneg p _) (chance_nonneg q _))
    zero_le_two) h₄
  have hp₀ := chance_nonneg p (tilted p q (box n) (d^τ))
  have hq₀ := chance_nonneg q (tilted p q (box n) (d^τ))
  have hp₁ := chance_nonneg p (tilted q p (box n) (d^τ))
  have hq₁ := chance_nonneg q (tilted q p (box n) (d^τ))
  have hop₀ := chance_nonneg p O
  have hoq₀ := chance_nonneg q O
  refine hw d hd (hdδ.trans (min_le_left _ _)) τ ε hτ hε hτε u hu (hlog.trans
    (mul_le_mul_of_nonneg_right hCD' (pow_nonneg hl J))) B W
    ((chance p (box R) O + chance q (box R) O)/2) (2*E+2*d^(5*(M:ℝ)))
    ![chance p (box n) (tilted p q (box n) (d^τ)),chance q (box n) (tilted q p (box n) (d^τ))]
    ![chance p (box R) O,chance q (box R) O]
    ![chance p (box R) (X p q ∩ O)-d^(5*(M:ℝ)),chance q (box R) (X q p ∩ O)-d^(5*(M:ℝ))]
    hB hW ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [Fin.forall_fin_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact ⟨hop₀,hoq₀⟩
  · simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [Real.rpow_neg hd.le]
    linarith only [h₁,h₂,h₃]
  · have := mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hd.le (5*(M:ℝ)))
    linarith only [hE,this]
  · simp only [Fin.forall_fin_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact ⟨hcor p hp p q hp hq,hcor q hq q p hq hp⟩
  · simp only [Fin.forall_fin_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact ⟨by linarith only [h₄,hq₀],by linarith only [h₅,hp₁]⟩
  · simp only [Fin.forall_fin_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact ⟨by linarith only [hoq₀],by linarith only [hop₀]⟩
  · simp only [Fin.forall_fin_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact ⟨hop,hoq⟩
  · refine harea.trans (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD'
      (Real.rpow_nonneg hd.le _)) hW) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
