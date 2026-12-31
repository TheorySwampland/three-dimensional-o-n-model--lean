module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Clip.Accumulation
import Mathlib.Tactic.Positivity

/-! Reconstruct the path from individually clipped differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Clip

open Critical Filter MeasureTheory Real Set
open Recovery.Plane (space)
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {M : VonNeumannAlgebra H} {j : space Q →ₗᵢ[ℂ] H}
    {σ L : ℝ} {n : ℕ} {Y : ℝ → Lp ℝ 2 Q.toMeasure}

structure Piece (M : VonNeumannAlgebra H) (j : space Q →ₗᵢ[ℂ] H)
    (L σ r : ℝ) (X : Lp ℝ 2 Q.toMeasure) (v : Field 2 → ℝ)
    (z : Lp ℝ 2 Q.toMeasure) : Prop where
  action : TraceAction M j L v
  ae : ⇑z =ᵐ[Q.toMeasure] v
  tame : Tame Q.toMeasure rate σ z
  error : ‖z - X‖ ≤ r

variable {r δ : ℝ}

theorem Piece.add {a : ℝ} {x d z u : Lp ℝ 2 Q.toMeasure} {v w : Field 2 → ℝ}
    (ha : 0 < a) (hd : 0 < δ) (h : Piece M j (a*L) (a*σ) (a*r) x v z)
    (h' : Piece M j L σ r d w u) :
    Piece M j ((a+δ)*L) ((a+δ)*σ) ((a+δ)*r) (x + δ • d)
      (fun ω => v ω + δ * w ω) (z + δ • u) where
  action := by
    have p := h.action.add (h'.action.smul δ)
    rw [abs_of_pos hd] at p
    rw [add_mul]
    exact p
  ae := by
    filter_upwards [Lp.coeFn_add z (δ • u),Lp.coeFn_smul δ u,h.ae,h'.ae] with ω h₁ h₂ h₃ h₄
    rw [h₁,Pi.add_apply,h₂,Pi.smul_apply,smul_eq_mul,h₃,h₄]
  tame := accumulate ha hd h.tame h'.tame
  error := by
    rw [add_sub_add_comm,← smul_sub]
    exact unit_error hd h.error h'.error

theorem path (hd : 0 < δ) (hσ : 0 < σ) (hL : 0 < L) (hr : 0 < r)
    (hN : (n:ℝ)*δ ≤ π) {X : ℕ → Lp ℝ 2 Q.toMeasure} {v : Field 2 → ℝ} {z : Lp ℝ 2 Q.toMeasure}
    (h : Piece M j L σ r (X 0) v z)
    (hs : ∀ i : ℕ, i < n → ∃ w u, Piece M j L σ r (δ⁻¹ • (X (i+1) - X i)) w u) :
    ∃ (V : ℕ → Field 2 → ℝ) (Z : ℕ → Lp ℝ 2 Q.toMeasure),
      (∀ i ≤ n, Piece M j ((1+π)*L) ((1+π)*σ) ((1+π)*r) (X i) (V i) (Z i)) ∧
      (∀ i < n, TraceAction M j (δ*L) (fun ω => V (i+1) ω - V i ω)) := by
  have hc (i : ℕ) : ∃ w u, i < n → Piece M j L σ r (δ⁻¹ • (X (i+1) - X i)) w u := by
    by_cases hi : i < n
    · obtain ⟨w,u,hu⟩ := hs i hi
      exact ⟨w,u,fun _ => hu⟩
    exact ⟨0,0,fun hu => (hi hu).elim⟩
  choose w u hu using hc
  let V : ℕ → Field 2 → ℝ := Nat.rec v (fun i f ω => f ω + δ * w i ω)
  let Z : ℕ → Lp ℝ 2 Q.toMeasure := Nat.rec z (fun i f => f + δ • u i)
  have hh (i : ℕ) (hi : i ≤ n) : Piece M j ((1+i*δ)*L) ((1+i*δ)*σ)
      ((1+i*δ)*r) (X i) (V i) (Z i) := by
    induction i with
    | zero =>
      simpa only [Nat.cast_zero,zero_mul,add_zero,one_mul] using
        (show Piece M j L σ r (X 0) (V 0) (Z 0) from h)
    | succ i ih =>
      have p := Piece.add (by positivity : 0 < 1+(i:ℝ)*δ) hd
        (ih (Nat.le_of_succ_le hi)) (hu i hi)
      rw [smul_inv_smul₀ hd.ne',add_comm (X i),sub_add_cancel] at p
      rw [Nat.cast_succ,add_mul (i:ℝ) 1 δ,one_mul,← add_assoc]
      exact p
  refine ⟨V,Z,?_,?_⟩
  · intro i hi
    have hδ : 1+(i:ℝ)*δ ≤ 1+π := add_le_add le_rfl ((mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hi : (i:ℝ) ≤ n) hd.le).trans hN)
    have p := hh i hi
    exact ⟨raise p.action (mul_le_mul_of_nonneg_right hδ hL.le),p.ae,
      p.tame.mono rate_pos (by positivity) (mul_le_mul_of_nonneg_right hδ hσ.le),
      p.error.trans (mul_le_mul_of_nonneg_right hδ hr.le)⟩
  · intro i hi
    have p := (hu i hi).action.smul δ
    rw [abs_of_pos hd] at p
    change TraceAction M j (δ*L) (fun ω => V i ω + δ * w i ω - V i ω)
    simp only [add_sub_cancel_left]
    exact p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Clip
end
