module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Wash.Contrast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Wash.Step
import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Buffered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One washing step for two laws read from the critical spins. The
bad mass of a logarithmic box is a small power of the bad masses that
pay for the outer ring, plus any fixed power of the scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Critical Finset MeasureTheory NonGaussian Reference StatisticalMechanics Meet
open Meet.Reading (project record)
open Recovery.Letter (Sensor Word)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

/-- The two laws agree on the inner box up to a common factor, outside
the exceptional event O of the ring and up to the mass E. -/
structure Thin {A : Type} [Fintype A] [MeasurableSpace A] (p q : Letters A) (r R : ℕ)
    (O : Set (Word A R)) (s E : ℝ) : Prop where
  inside : box r ⊆ box R
  ring : ReadsOn (fun i : ↥(box R) => ¬ i.val ∈ box r) fun y => if y ∈ O then 1 else 0
  left : ∀ Γ : Set (Word A r), chance p (box r) Γ ≤ Real.exp s * chance q (box r) Γ +
    (chance p (box R) ({y | project inside y ∈ Γ} ∩ O) + E)
  right : ∀ Γ : Set (Word A r), chance q (box r) Γ ≤ Real.exp s * chance p (box r) Γ +
    (chance q (box R) ({y | project inside y ∈ Γ} ∩ O) + E)

/-- A law of letters read from a critical state with common flip e. -/
structure Read {A : Type} [Fintype A] [MeasurableSpace A] (ν : ProbabilityMeasure Ω)
    (e : A ≃ A) (q : Letters A) : Prop where
  sensor : ∃ (c : Site) (L : ℕ) (P : Sensor A c L), Flips P e ∧
    ∀ N (v : Word A N), P.mass ν v = entries q (box N) v

variable {A : Type} [Fintype A] [MeasurableSpace A] {ν : ProbabilityMeasure Ω} {e : A ≃ A}
    {p q : Letters A} {r R n : ℕ} {O : Set (Word A R)} {s E t : ℝ}

theorem Read.flip (h : Read ν e q) {β : ℝ} (hν : IsFreeBoundaryState β ν) {N : ℕ} (y : Word A N) :
    entries q (box N) (fun i => e (y i)) = entries q (box N) y := by
  obtain ⟨c,L,P,he,hq⟩ := h.sensor
  rw [← hq,← hq,mass_flip hν P he]

theorem Thin.symm (h : Thin p q r R O s E) : Thin q p r R O s E := ⟨h.inside,h.ring,h.right,h.left⟩

variable [MeasurableSingletonClass A]

theorem Thin.cost (h : Thin p q r R O s E) (hn : box n ⊆ box r) (ht : 0 < t) (ht' : t ≤ 1)
    (hs : s ≤ t/2) :
    (chance p (box n) (tilted p q (box n) t) + chance q (box n) (tilted p q (box n) t))/2 ≤
      t⁻¹ * (chance p (box R) ({y | project (hn.trans h.inside) y ∈ tilted p q (box n) t} ∩ O)
        + E) := by
  have hl := h.left {y | project hn y ∈ tilted p q (box n) t}
  rw [chance_pull,chance_pull] at hl
  exact tilted_cost ht ht' hs hl

private theorem ratio_power {γ y d : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 3) (hd : 0 < d) {n r : ℕ}
    (hr : d^(-y) ≤ 2*(r:ℝ)+1) :
    ((2*(n:ℝ)+1)/(2*(r:ℝ)+1))^γ ≤ (2*(n:ℝ)+1)^3 * d^(γ*y) := by
  have h₁ : (2*(n:ℝ)+1)/(2*(r:ℝ)+1) ≤ (2*(n:ℝ)+1)*d^y := by
    rw [div_le_iff₀ (by positivity),mul_assoc]
    refine le_mul_of_one_le_right (by positivity) ?_
    have := mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg hd.le y)
    rwa [← Real.rpow_add hd,add_neg_cancel,Real.rpow_zero] at this
  refine (Real.rpow_le_rpow (by positivity) h₁ hγ).trans ?_
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hd.le _),← Real.rpow_mul hd.le,mul_comm y γ,
    ← Real.rpow_natCast]
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ?_ (by exact_mod_cast hγ'))
    (Real.rpow_nonneg hd.le _)
  have : (0:ℝ) ≤ n := Nat.cast_nonneg n
  linarith only [this]

theorem wash_stage : ∃ γ : ℝ, 2 < γ ∧ γ < 3 ∧ ∀ y v : ℝ, 0 < y → (γ-2)*y ≤ 1 →
    v ≤ (γ-2)*y/20 → ∀ (C : ℝ) (J M : ℕ), 1 ≤ C → 1 ≤ M → ∃ δ > (0:ℝ), δ ≤ 1 ∧
      ∀ ν : ProbabilityMeasure Ω, IsFreeBoundaryState betaChi ν →
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] (e : A ≃ A)
        (p q : Letters A), Read ν e p → Read ν e q →
      ∀ d : ℝ, 0 < d → d ≤ δ → ∀ τ ε : ℝ, 0 ≤ τ → 0 ≤ ε → τ+2*ε ≤ (γ-2)*y/100 →
      ∀ n r R : ℕ, 1 ≤ n → n ≤ r → (2*(n:ℝ)+1)^3 ≤ C*(1-Real.log d)^J → d^(-y) ≤ 2*(r:ℝ)+1 →
      ∀ (O : Set (Word A R)) (s E W : ℝ), Thin p q r R O s E → s ≤ d^τ/2 → E ≤ C*d^(5*(M:ℝ)) →
        0 ≤ W → chance p (box R) O ≤ d^(1/2:ℝ) → chance q (box R) O ≤ d^(1/2:ℝ) →
        (chance p (box R) O + chance q (box R) O)/2 ≤
          C*d^(-(2*y+v+2*(τ+ε)+2*ε))*W + d^(4*(M:ℝ)) →
        badMass (record p q (box n)) (d^τ) ≤ d^((γ-2)*y/4)*W + d^(3*(M:ℝ)) := by
  obtain ⟨γ,hγ,hγ',h⟩ := chance_correlation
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
  let D := 2*C*K
  have hC₀ := zero_lt_one.trans_le hC
  have hK₀ := zero_lt_one.trans_le hK
  have hCD : 2*C ≤ D := le_mul_of_one_le_right (by positivity) hK
  have hKD : K ≤ D := by
    have : K ≤ C*K := le_mul_of_one_le_left hK₀.le hC
    unfold D
    linarith only [this,hK₀]
  have hCD' : C ≤ D := by linarith only [hCD,hC₀]
  obtain ⟨δ,hδ,hw⟩ := wash_step (β := γ) (y := y) (v := v) (b := b) (α := 1/(j:ℝ)) (C := D) (J := J)
    (M := M) hy.le rfl hb hb₁ hv (hC.trans hCD') hM (by positivity)
    ((div_le_one hj₀).mpr (by exact_mod_cast (one_le_two.trans hj))) (by
      rw [mul_one_div,div_le_iff₀ hj₀]
      rw [div_le_iff₀ hb] at hjk
      linarith only [hjk])
  refine ⟨min δ 1,lt_min hδ one_pos,min_le_right _ _,?_⟩
  intro ν hν A _ _ _ e p q hp hq d hd hdδ τ ε hτ hε hτε n r R hn hnr hlog hr O s E W hthin hs hE hW
    hop hoq harea
  have hd₁ := hdδ.trans (min_le_right _ _)
  have ht : 0 < d^τ := Real.rpow_pos_of_pos hd τ
  have ht₁ : d^τ ≤ 1 := Real.rpow_le_one hd.le hd₁ hτ
  have hl : 0 ≤ 1-Real.log d := by linarith only [Real.log_nonpos hd.le hd₁]
  have hnR : box n ⊆ box r := LayerBridge.Surface.box_mono hnr
  let u := (2*(n:ℝ)+1)^3
  have hu : 0 ≤ u := by positivity
  let B := badMass (record p q (box n)) (d^τ)
  let X (p q : Letters A) := {y | project (hnR.trans hthin.inside) y ∈ tilted p q (box n) (d^τ)}
  have hcor (w : Letters A) (hw : Read ν e w) (a b : Letters A) (ha : Read ν e a) (hb : Read ν e b) :
      chance w (box R) (X a b ∩ O) ≤ 2*chance w (box n) (tilted a b (box n) (d^τ)) *
        chance w (box R) O + D*u*d^(γ*y)*chance w (box R) O^(1-1/(j:ℝ)) := by
    obtain ⟨c,L,P,he,hP⟩ := hw.sensor
    refine (hc ν hν w P e he hP n r R hn hnr (hnR.trans hthin.inside) _
      (tilted_flip (ha.flip hν) (hb.flip hν) _) O hthin.ring).trans (add_le_add le_rfl ?_)
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (chance_nonneg w O) _)
    refine (mul_le_mul_of_nonneg_left (ratio_power (by linarith only [hγ]) hγ'.le hd hr)
      hK₀.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKD hu)
      (Real.rpow_nonneg hd.le _)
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
    ((chance p (box R) O + chance q (box R) O)/2) (2*E)
    ![chance p (box n) (tilted p q (box n) (d^τ)),chance q (box n) (tilted q p (box n) (d^τ))]
    ![chance p (box R) O,chance q (box R) O]
    ![chance p (box R) (X p q ∩ O),chance q (box R) (X q p ∩ O)] hB hW ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end
