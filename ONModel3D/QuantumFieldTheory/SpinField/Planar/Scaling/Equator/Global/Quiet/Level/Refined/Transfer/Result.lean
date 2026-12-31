module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transfer.Domain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Even comparison of the full signed charges. The same
sequence of finite tests is used in both states and in the
vacuum, after all three domains are known. -/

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

variable [TopologicalSpace.SeparableSpace H]

theorem Uniform.limit {r : ℝ} (u : Uniform D A B Ω x y r)
    (h : Domain D A B Ω Ω) (a : Triple D A B) (hi : join (join D A) B ≤ M)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hΩ : ‖Ω‖ = 1) (p : Admissible M x Ω) (q : Admissible M y Ω) :
    |fee D A B Ω x + fee D A B Ω y - 2*fee D A B Ω Ω| ≤ r := by
  obtain ⟨S,hS⟩ := a.right
  have hx' := a.tendsto_test hS hΩ (u.domain h a hi hx hΩ p q)
  have hy' := a.tendsto_test hS hΩ (u.swap.domain h a hi hy hΩ q p)
  have hΩ' := a.tendsto_test hS hΩ h
  exact le_of_tendsto ((hx'.add hy').sub (hΩ'.const_mul 2)).abs
    (.of_forall fun n => u _ (hS.factor n) (hS.subset n))

theorem even (h : Growth M Ω D A B P m) (a : Triple D A B)
    (hi : join (join D A) B ≤ M)
    (q : Square M Ω x C) (q' : Square M Ω y C) (v : Quarter.Even M Ω x y ε)
    (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hp : 0 ≤ P)
    (hC : 0 ≤ C) (hk : 4 ≤ k) (hc : C ≤ k) (hm : 2*((m+1:ℕ):ℝ) ≤ k)
    (he : 0 ≤ ε) (he' : ε+4*exp (-k) ≤ 1) :
    |fee D A B Ω x + fee D A B Ω y - 2*fee D A B Ω Ω| ≤ error (P+8) (m+1) k ε := by
  let : Nontrivial H := ⟨Ω,0,norm_ne_zero_iff.mp (hΩ.trans_ne one_ne_zero)⟩
  have h₀ := h.domain hΩ hi (x := Ω) ⟨1,one_mem _,rfl⟩
  have u : Uniform D A B Ω x y (error (P+8) (m+1) k ε) :=
    fun _ hf hl => finite h a hi hf hl q q' v hΩ hx hy hp hC hk hc hm he he'
  exact u.limit h₀ a hi hx hy hΩ (admissible q hΩ hx hC) (admissible q' hΩ hy hC)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transfer
