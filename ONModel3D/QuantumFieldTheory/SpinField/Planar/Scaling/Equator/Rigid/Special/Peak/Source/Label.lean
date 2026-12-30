module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Degree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A uniform power price on all fixed lattice walls determines
one radial label. The output on every positive plane is retained. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Set Filter Real Stress.Fixed Peak.Wall.Width
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Mixing (Priced factor factor_pos)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Exclusion.Delete.Exterior (System)
open Thermal.Dose.Transport.Physical (radial)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)

variable {ι : Type*} {u : Ultrafilter ι} {N : ι → ℕ} {X : ι → Observable}
    {n k : ℕ} {A : ℝ} {P : Fiber} {C : Frame P (u : Filter ι)}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {j : P.E → H} {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}

def PowerPrice (u : Ultrafilter ι) (N : ι → ℕ) (X : ι → Observable) (n : ℕ) : Prop :=
  ∃ B > (0 : ℝ), ∀ b > (0 : ℝ), Priced ↑u (fun i => ⌊b * N i⌋₊) X (B / b ^ n)

structure Label (C : Frame P (u : Filter ι)) (N : ι → ℕ) (j : P.E → H)
    (J : Conjugation H) (l : Flow (Motion H)) (p : ℝ → H →L[ℂ] H)
    (X : ι → Observable) (n : ℕ) (U : H) : Prop where
  degree : radial J l p (exp (-1)) U = exp (-(n : ℝ)) • U
  read : ∀ t > 0, Reading C N j X t (output J l p t ((t ^ n)⁻¹ • U))

theorem Label.unit {U : H} (h : Label C N j J l p X n U) :
    Reading C N j X 1 (output J l p 1 U) := by
  simpa only [one_pow, inv_one, one_smul] using h.read 1 one_pos

theorem PowerPrice.label [CompleteSpace P.E]
    {S : Thermal.Exclusion.Delete.Exterior.Motion P} (h : PowerPrice u N X n)
    (he : Evolution C S N j J l p) (hs : System C S N k A)
    (ht : Current.BoundedTwist) (hn : Tendsto N u atTop) :
    ∃ U : H, Label C N j J l p X n U := by
  obtain ⟨B, hB, hprice⟩ := h
  obtain ⟨x, hx, hread, hbound⟩ := he.orbit hs ht hn
    (fun b hb => ⟨_, div_pos hB (pow_pos hb.1 n), hprice b hb.1⟩)
  have hp (s : ℝ) (hs' : 0 < s) : s ^ n * ‖x s‖ ≤ A * B * (factor k) ^ n := by
    have hf := factor_pos k
    have hb := div_pos hs' hf
    have hv := hbound _ hb _ (div_pos hB (pow_pos hb n)) (hprice _ hb)
    rw [mul_div_cancel₀ _ hf.ne'] at hv
    refine (mul_le_mul_of_nonneg_left hv (pow_nonneg hs'.le _)).trans_eq ?_
    rw [div_pow]
    field_simp
  refine ⟨x 1, ?_, ?_⟩
  · have hr : exp (-1) ∈ Ioc (0 : ℝ) 1 :=
      ⟨exp_pos _, exp_le_one_iff.mpr (by norm_num)⟩
    rw [radial_degree he.heats hx hp hr, ← exp_natCast_mul, mul_neg_one]
  · intro t ht'
    have hv : (t ^ n)⁻¹ • x 1 = x t :=
      (inv_smul_eq_iff₀ (pow_ne_zero n ht'.ne')).mpr (power_constant he.heats hx hp ht').symm
    rw [hv]
    exact hread _ ht'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
