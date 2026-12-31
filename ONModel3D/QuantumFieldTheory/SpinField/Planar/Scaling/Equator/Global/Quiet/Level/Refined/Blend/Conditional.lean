module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Blend.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Form.Conditional
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Approx.Operator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The signed conditional charge is affine on all the bounded
preparations whenever the normalized branch price is polynomial.
All four relative terms obey the same elementary operator estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Blend

open ContinuousLinearMap
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply expect_star_mul)
open Read.Align (Close start start_norm contract)
open scoped ComplexOrder InnerProductSpace

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra H} {Ω x y : H} {Y W : H →L[ℂ] H} {t ε : ℝ}

open Corner.Mix (Together)
open Read.Mix (expect_smul)
variable {U V : H →L[ℂ] H} {r P : ℝ} {F : H → ℝ}

open Refined.Form (conditional information Triple Domain)
open UniqueCFT.Entropy.PulseWord.Algebra (join anti le_join_left le_join_right chargeAt join_le)
open Corner.Mix (reading reading_smul reading_nonneg)
open Read.Mix (direction direction_unit direction_smul norm_direction)
open scoped ENNReal

variable {D A B : VonNeumannAlgebra H} {C s : ℝ} {m : ℕ}

def Growth (M : VonNeumannAlgebra H) (Ω : H) (D A B : VonNeumannAlgebra H)
    (C : ℝ) (m : ℕ) : Prop :=
  ∀ s : ℝ, 1 ≤ s → ∀ Y ∈ M.commutant, ‖Y‖ ≤ Real.exp s → ‖Y Ω‖ = 1 →
    chargeAt (Y Ω) D (join D A) B ≤ ENNReal.ofReal (C * s^m)

def fee (D A B : VonNeumannAlgebra H) (Ω x : H) := conditional D A B x Ω

theorem Growth.domain (g : Growth M Ω D A B C m) (hΩ : ‖Ω‖ = 1)
    (hi : join (join D A) B ≤ M) (hx : Prepared M Ω x) : Domain D A B x Ω := by
  obtain ⟨Y,hY,rfl⟩ := hx
  refine ⟨Corner.Approx.prepared hΩ (anti hi hY),fun hy => ?_⟩
  let Z := (‖Y Ω‖:ℂ)⁻¹ • Y
  have hZ : Z ∈ M.commutant := M.commutant.toStarSubalgebra.smul_mem hY _
  have hs : (1:ℝ) ≤ ‖Z‖+1 := le_add_of_nonneg_left (norm_nonneg _)
  have hz : ‖Z‖ ≤ Real.exp (‖Z‖+1) := by linarith only [Real.add_one_le_exp (‖Z‖+1)]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (g _ hs Z hZ hz (norm_direction hy))

variable [TopologicalSpace.SeparableSpace H]

theorem Growth.affine (g : Growth M Ω D A B C m) (hΩ : ‖Ω‖ = 1)
    (h : Triple D A B) (hi : join (join D A) B ≤ M) : Affine M Ω (fee D A B Ω) := by
  constructor
  · intro x _ a ha
    simp only [fee,conditional,information,reading_smul _ _ _ ha,direction_smul ha,norm_smul,
      Complex.norm_real,Real.norm_of_nonneg ha.le,mul_pow]
    ring
  intro x y u v hx hy hu hv he
  exact h.sum (he.mono hi) hΩ (g.domain hΩ hi hx) (g.domain hΩ hi hy)
    (g.domain hΩ hi hu) (g.domain hΩ hi hv)

omit [TopologicalSpace.SeparableSpace H] in
theorem read_bound (hΩ : ‖Ω‖ = 1) (hY : Y ∈ M.commutant)
    (hn : ‖Y‖ ≤ Real.exp s) (hy : ‖Y Ω‖ = 1) :
    0 ≤ Corner.Mix.reading M (Y Ω) Ω ∧ Corner.Mix.reading M (Y Ω) Ω ≤ 2*s := by
  refine ⟨reading_nonneg _ _ hΩ,?_⟩
  have hc := (Corner.Approx.operator_bound hY hΩ hn
    (norm_pos_iff.mp (zero_lt_one.trans_eq hy.symm))).2
  rw [hy,Real.log_pow,Real.log_div one_ne_zero (Real.exp_pos _).ne',Real.log_one,
    Real.log_exp,Nat.cast_ofNat] at hc
  rw [Corner.Mix.reading,hy,one_pow,one_mul]
  linarith only [hc]

omit [TopologicalSpace.SeparableSpace H] in
theorem vacuum_reading (M : VonNeumannAlgebra H) (hΩ : ‖Ω‖ = 1) : Corner.Mix.reading M Ω Ω = 0 := by
  let : Nontrivial H := ⟨Ω,0,by intro he; rw [he,norm_zero] at hΩ; exact zero_ne_one hΩ⟩
  have hn : ‖(1 : H →L[ℂ] H)‖ ≤ Real.exp 0 := by rw [CStarRing.norm_one,Real.exp_zero]
  have he := read_bound hΩ (one_mem M.commutant) hn hΩ
  rw [one_apply_eq_self,mul_zero] at he
  exact le_antisymm he.2 he.1

omit [TopologicalSpace.SeparableSpace H] in
theorem Growth.polynomial (g : Growth M Ω D A B C m) (hΩ : ‖Ω‖ = 1) (hC : 0 ≤ C)
    (hi : join (join D A) B ≤ M) : Polynomial M Ω (fee D A B Ω) (C+8) (m+1) := by
  intro s hs Y hY hn hy
  have hs' := zero_lt_one.trans_le hs
  have hq (N : VonNeumannAlgebra H) (hn' : N ≤ join (join D A) B) :=
    read_bound hΩ (anti (hn'.trans hi) hY) hn hy
  have h₁ := hq _ (le_join_left ..)
  have h₂ := hq _ (join_le.mpr ⟨(le_join_left D A).trans (le_join_left ..),le_join_right ..⟩)
  have h₃ := hq D ((le_join_left ..).trans (le_join_left ..))
  have h₄ := hq _ le_rfl
  have hc := ENNReal.toReal_mono ENNReal.ofReal_ne_top (g s hs Y hY hn hy)
  rw [ENNReal.toReal_ofReal (by positivity)] at hc
  have hm : C*s^m ≤ C*s^(m+1) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by omega)) hC
  have hp : s ≤ s^(m+1) := by simpa using pow_le_pow_right₀ hs (show 1 ≤ m+1 by omega)
  rw [fee,conditional,information,direction_unit hy,hy,one_pow,one_mul,abs_le]
  have h₀ := ENNReal.toReal_nonneg (a := chargeAt (Y Ω) D (join D A) B)
  constructor <;> linarith only [hc,h₀,h₁,h₂,h₃,h₄,hm,hp,mul_nonneg hC (pow_nonneg hs'.le m)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Blend
