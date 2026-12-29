module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Path.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control.Limit

/-! Long ready segments use the physical hole, while the finitely
many short segments share one bound. The same decay rate then
controls every starting position and every segment length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Path

open Critical Reference Filter MeasureTheory Finset
open Reference.Action Reference.Action.Series
open Letter.Packet Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period.Local.Control (Bound bound_norm of_limit size_mono)
open LocalTest (regular reverse)
open Meet.Reading.Orbit
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Digit.Hole (ancestor residue radius ShiftedTail)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}

private theorem map_bound {P : Module.End ℝ (regular v.fixed)} (hP : Extends P)
    (k p : ℕ) (hp : 2 ≤ p) :
    Bound (fun x => Moment.size v.fixed k p (P x).val) := by
  obtain ⟨H,hH⟩ := hP
  have h : Bound (fun x : regular v.fixed => ‖(P x).val‖) :=
    (bound_norm.smul (norm_nonneg H)).mono fun x => by
      rw [← hH x]
      exact H.le_opNorm x.val
  exact of_limit (U := fun _ => P) (fun _ => h) (fun _ => tendsto_const_nhds) k p hp

theorem short_size (v : Model Q Δ m A) (L k p : ℕ) (hp : 2 ≤ p) :
    ∃ l q : ℕ, p ≤ q ∧ ∃ C ≥ (0:ℝ),
      ∀ (n : ℕ) (z : Site), n < L → z ∈ box (radius m n) → ∀ x : regular v.fixed,
        Moment.size v.fixed k p (Digit.Hole.segmentMap v n z x).val ≤
          C * Moment.size v.fixed l q x.val := by
  let I := (range L).sigma (fun n => box (radius m n))
  let F (i : (Σ _ : ℕ, Site)) (x : regular v.fixed) :=
    Moment.size v.fixed k p (Digit.Hole.segmentMap v i.1 i.2 x).val
  have hF (i : (Σ _ : ℕ, Site)) : Bound (F i) := by
    refine map_bound ⟨(Meet.Reading.Orbit.step v.fixed ^ i.1).comp
      (Meet.Restart.Layer.translate v.homogeneous i.2),fun x => ?_⟩ k p hp
    exact (Digit.Hole.segmentMap_val v i.1 i.2 x).symm
  obtain ⟨l,q,hq,C,hC,hs⟩ := Bound.sum (I := I) (fun i _ => hF i)
  refine ⟨l,max p q,le_max_left _ _,C,hC,fun n z hn hz x => ?_⟩
  have hi : (⟨n,z⟩ : Σ _ : ℕ, Site) ∈ I := mem_sigma.mpr ⟨mem_range.mpr hn,hz⟩
  have hb := single_le_sum (f := fun i => F i x) (fun _ _ => Moment.size_nonneg ..) hi
  exact hb.trans ((hs x).trans
    (mul_le_mul_of_nonneg_left (size_mono hq (le_max_right _ _) le_rfl x) hC))

theorem ready_size (v : Model Q Δ m A) (hspace : ShiftedTail v) {T : ℝ}
    (hT : 3 ≤ T) (L k p : ℕ) (hp : 2 ≤ p) :
    ∃ l q : ℕ, p ≤ q ∧ ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (u : Site) (N : ℕ), Ready m L u N →
        ∀ start n : ℕ, start+n ≤ N → ∀ x : regular v.fixed, readings v T x = 0 →
          Moment.size v.fixed k p (Digit.Hole.segmentMap v n
            (residue m n (ancestor m start u)) x).val ≤
            C * ((width m:ℝ)^(-T)*ρ)^n * Moment.size v.fixed l q x.val := by
  obtain ⟨l₁,q₁,hq₁,C₁,ρ,hC₁,hρ,hρ',h₁⟩ := Digit.Hole.shifted_size v hspace hT L k p hp
  obtain ⟨l₂,q₂,hq₂,C₂,hC₂,h₂⟩ := short_size v L k p hp
  let θ := (width m:ℝ)^(-T)*ρ
  have hw : 1 < (width m:ℝ) := one_lt_two.trans v.wide
  have hθ : 0 < θ := mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hw) _) hρ
  have hθ' : θ < 1 := by
    have hpow : (width m:ℝ)^(-T) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hw.le (neg_nonpos.mpr (by linarith only [hT]))).trans_eq
        (Real.rpow_zero _)
    exact (mul_le_of_le_one_left hρ.le hpow).trans_lt hρ'
  let C := C₁+C₂*(θ^L)⁻¹
  have hC : 0 ≤ C :=
    add_nonneg hC₁ (mul_nonneg hC₂ (inv_nonneg.mpr (pow_nonneg hθ.le _)))
  refine ⟨max l₁ l₂,max q₁ q₂,hq₁.trans (le_max_left _ _),C,ρ,hC,hρ,hρ',?_⟩
  intro u N hready start n hn x hx
  let z := residue m n (ancestor m start u)
  let X := Moment.size v.fixed (max l₁ l₂) (max q₁ q₂) x.val
  have hX : 0 ≤ X := Moment.size_nonneg ..
  change Moment.size v.fixed k p (Digit.Hole.segmentMap v n z x).val ≤ C*θ^n*X
  by_cases hl : L ≤ n
  · refine (h₁ n z (hready start n hn hl) x hx).trans ?_
    have hm := size_mono (hp.trans hq₁) (le_max_left q₁ q₂) (le_max_left l₁ l₂) x
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg hC₂ (inv_nonneg.mpr (pow_nonneg hθ.le _))))
      (pow_nonneg hθ.le _)) hm (Moment.size_nonneg ..) (mul_nonneg hC (pow_nonneg hθ.le _))
  · refine (h₂ n z (lt_of_not_ge hl) (Digit.Hole.residue_mem ..) x).trans ?_
    have hm := size_mono (hp.trans hq₂) (le_max_right q₁ q₂) (le_max_right l₁ l₂) x
    have hpow : 1 ≤ (θ^L)⁻¹ * θ^n := by
      rw [mul_comm,← div_eq_mul_inv]
      exact (one_le_div (pow_pos hθ _)).mpr
        (pow_le_pow_of_le_one hθ.le hθ'.le (le_of_not_ge hl))
    have hcoef : C₂ ≤ C*θ^n := calc
      _ ≤ C₂*((θ^L)⁻¹*θ^n) := le_mul_of_one_le_right hC₂ hpow
      _ = (C₂*(θ^L)⁻¹)*θ^n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁) (pow_nonneg hθ.le _)
    exact mul_le_mul hcoef hm (Moment.size_nonneg ..) (mul_nonneg hC (pow_nonneg hθ.le _))

theorem ready_initial_size (s : Setup v r) (hspace : ShiftedTail v) {T : ℝ}
    (hT : 3 ≤ T) (L k p : ℕ) (hp : 2 ≤ p) :
    ∃ l q : ℕ, p ≤ q ∧ ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (u : Site) (N : ℕ), Ready m L u N →
        ∀ start n : ℕ, start+n ≤ N →
          ∀ x : Series (Fin r) (regular v.fixed), readings v T (term 0 x) = 0 →
            Moment.size v.fixed k p (term 0 (walk s (ancestor m start u) n x)).val ≤
              C * ((width m:ℝ)^(-T)*ρ)^n * Moment.size v.fixed l q (term 0 x).val := by
  obtain ⟨l,q,hq,C,ρ,hC,hρ,hρ',h⟩ := ready_size v hspace hT L k p hp
  refine ⟨l,q,hq,C,ρ,hC,hρ,hρ',fun u N hr start n hn x hx => ?_⟩
  rw [segment_initial]
  exact h u N hr start n hn (term 0 x) hx

theorem ready_initial_at (s : Setup v r) (hspace : ShiftedTail v) {T γ : ℝ}
    (hT : 3 ≤ T) (hγ : γ ≤ T) (L k p : ℕ) (hp : 2 ≤ p) :
    ∃ l q : ℕ, p ≤ q ∧ ∃ C ≥ (0:ℝ),
      ∀ (u : Site) (N : ℕ), Ready m L u N →
        ∀ start n : ℕ, start+n ≤ N →
          ∀ x : Series (Fin r) (regular v.fixed), readings v T (term 0 x) = 0 →
            Moment.size v.fixed k p (term 0 (walk s (ancestor m start u) n x)).val ≤
              C * ((width m:ℝ)^(-γ))^n * Moment.size v.fixed l q (term 0 x).val := by
  obtain ⟨l,q,hq,C,ρ,hC,hρ,hρ',h⟩ := ready_initial_size s hspace hT L k p hp
  have hb : (1:ℝ) ≤ width m := one_le_two.trans v.wide.le
  have hs : 0 ≤ (width m:ℝ)^(-T) * ρ :=
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hb) _) hρ.le
  have hscale : (width m:ℝ)^(-T) * ρ ≤ (width m:ℝ)^(-γ) :=
    (mul_le_of_le_one_right (Real.rpow_nonneg (zero_le_one.trans hb) _) hρ'.le).trans
      (Real.rpow_le_rpow_of_exponent_le hb (neg_le_neg hγ))
  refine ⟨l,q,hq,C,hC,fun u N hr start n hn x hx => (h u N hr start n hn x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hscale n) hC) (Moment.size_nonneg ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Path
end
