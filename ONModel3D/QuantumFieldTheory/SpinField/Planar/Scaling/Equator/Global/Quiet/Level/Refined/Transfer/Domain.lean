module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transfer.Test
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite test estimate forces finiteness of both full
charges. Relative entropy is controlled by the external square
bound and monotonicity on subalgebras. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transfer

open Filter Real
open Read.Mix (direction norm_direction direction_unit)
open Quarter (Square)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M D A B F : VonNeumannAlgebra H} {Ω x y : H} {Y Z W : H →L[ℂ] H}
    {k C ε P : ℝ} {m n : ℕ} {f : H → ℝ}

open Form (Triple Domain information conditional test)
open Blend (fee Growth)
open Read.Mix (gain gain_unit gain_nonneg)
open Corner.Mix (Admissible reading_unit reading_nonneg reading_mono)
open scoped ENNReal

local notation "R" => Corner.Mix.reading

theorem admissible [Nontrivial H] (q : Square M Ω x C) (hΩ : ‖Ω‖ = 1)
    (hx : ‖x‖ = 1) (hC : 0 ≤ C) : Admissible M x Ω := by
  constructor
  · obtain ⟨V,hV,_,ht⟩ := sequence q hΩ hx hC (le_max_left 1 C) (le_max_right 1 C)
    intro a ha he
    refine tendsto_nhds_unique ((a.continuous.tendsto _).comp ht) ?_
    refine tendsto_const_nhds.congr fun n => ?_
    change 0 = a (V n Ω)
    rw [← mul_apply_eq_comp,VonNeumannAlgebra.mem_commutant_iff.mp (hV n).remote _ ha,
      mul_apply_eq_comp,he,map_zero]
  intro _
  rw [direction_unit hx]
  apply Dual.prepared_finite (A := C+1) hΩ hx
  intro n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  have hc : C ≤ 2*((C+1)/n)*exp n := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hn₀]
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (n:ℝ)) hC,
      add_one_le_exp (n:ℝ),hC,hn',mul_nonneg hC hn₀.le]
  obtain ⟨Z,hZ,hl,he⟩ := q.prepare hx hΩ (one_le_exp hn₀.le)
    (show 0 < (C+1)/(n:ℝ) by positivity) hc hC
  exact ⟨Z,hZ,hl,he.trans (div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (log_nonneg hn'))) hn₀.le)⟩

theorem below (h : Admissible M x Ω) (hΩ : ‖Ω‖ = 1) (hi : join (join D A) B ≤ M)
    (hl : F ≤ B) :
    gain F D (join D A) x ≤ test F D (join D A) x Ω + 2*R M x Ω := by
  have h₁ : D ≤ M := ((le_join_left D A).trans (le_join_left ..)).trans hi
  have h₂ : join (join D A) F ≤ M := (join_mono le_rfl hl).trans hi
  rw [test]
  linarith only [reading_nonneg (join D A) x hΩ,reading_nonneg (join D F) x hΩ,
    reading_mono h hΩ h₁,reading_mono h hΩ h₂]

theorem above (h : Domain D A B Ω Ω) (a : Triple D A B) (hΩ : ‖Ω‖ = 1)
    (hf : Factor F) (hl : F ≤ B) :
    test F D (join D A) Ω Ω ≤ information D A B Ω := by
  have hn := norm_ne_zero_iff.mp (hΩ.trans_ne one_ne_zero)
  have hh := h.charge hn
  rw [direction_unit hΩ] at hh
  have hu := ENNReal.toReal_mono hh (change_le hf hl Ω D (join D A))
  rw [change,ENNReal.toReal_ofReal (sub_nonneg.mpr
    (hf.mutual_mono hΩ (le_join_left D A) (a.apart.symm.mono hl le_rfl)))] at hu
  simp only [test,information,Blend.vacuum_reading _ hΩ,add_zero,sub_zero,
    gain_unit hΩ,direction_unit hΩ,hΩ,one_pow,one_mul]
  exact hu

def Uniform (D A B : VonNeumannAlgebra H) (Ω x y : H) (r : ℝ) : Prop :=
  ∀ F, Factor F → F ≤ B →
    let f z := test F D (join D A) z Ω
    |f x + f y - 2*f Ω| ≤ r

variable {r : ℝ}

theorem Uniform.swap (h : Uniform D A B Ω x y r) : Uniform D A B Ω y x r := by
  intro F hf hl
  dsimp only
  rw [add_comm]
  exact h _ hf hl

theorem Uniform.domain (u : Uniform D A B Ω x y r)
    (h : Domain D A B Ω Ω) (a : Triple D A B) (hi : join (join D A) B ≤ M)
    (hx : ‖x‖ = 1) (hΩ : ‖Ω‖ = 1) (p : Admissible M x Ω) (q : Admissible M y Ω) :
    Domain D A B x Ω := by
  refine ⟨p.mono hΩ hi,fun _ => ?_⟩
  rw [direction_unit hx]
  let c := r + 2 * (R M x Ω + R M y Ω + information D A B Ω)
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := c))
    (chargeAt_le fun F hf hl => ENNReal.ofReal_le_ofReal ?_)
  rw [← gain_unit hx]
  have ht := abs_le.mp (u F hf hl)
  have hh := gain_nonneg hf (le_join_left D A) (a.apart.symm.mono hl le_rfl) y
  unfold c
  linarith only [ht.2,above h a hΩ hf hl,hh,below p hΩ hi hl,below q hΩ hi hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transfer
