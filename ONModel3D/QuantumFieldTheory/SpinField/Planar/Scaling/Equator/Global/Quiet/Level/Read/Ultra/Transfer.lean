module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Ultra.Action
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform estimate on finite successful branches passes to a
physical operator of arbitrary norm. The residual price is scaled
by the square of the operator bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Lift

open Filter Mix Strong Equator.Loop.Time.Light
open UniqueCFT.Entropy.PulseWord.Algebra

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)] {U : Ultrafilter ι}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : H →ₗᵢ[ℂ] Ultra.Space U E} {A D R F M : VonNeumannAlgebra H}
    {a b c m : ∀ i, VonNeumannAlgebra (E i)} {Ω : H} {W : Ultra.sections E} {C ε K : ℝ}
    {Y : H →L[ℂ] H}

theorem transfer {n : ι → ℕ} (hn : Tendsto n U atTop) (ha : Local J A a)
    (hd : Matches J D b) (hr : Local J R c) (hm : Local J M.commutant (fun i => (m i).commutant))
    (hf : Factor F) (hF : F ≤ A) (hD : Apart D F) (hR : Apart R F)
    (hw : Ultra.vector U W = J Ω) (hW : ∀ i, ‖W.val i‖ = 1) (hε : 0 ≤ ε)
    (h : ∀ᶠ i in U, Open.Controls (W.val i) (a i) (b i) (c i) (m i) C ε)
    (hy : Y ∈ M.commutant) (hY : ‖Y‖ < K) :
    gain F D R (Y Ω) ≤ C * ‖Y Ω‖^2 + (3*K)^2 * ε := by
  have hK := (norm_nonneg _).trans_lt hY
  have hΩ : ‖Ω‖ = 1 := by
    have hv := Ultra.norm_vector U W
    rw [hw,J.norm_map] at hv
    exact tendsto_nhds_unique hv (tendsto_const_nhds.congr fun i => (hW i).symm)
  have : Nontrivial H := ⟨Ω,0,fun e => by simp [e] at hΩ⟩
  have hsmall : ‖(K:ℂ)⁻¹ • Y‖ < 1 := by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hK.le,
      inv_mul_lt_iff₀ hK,mul_one]
    exact hY
  obtain ⟨T,hT,hb,he⟩ := contraction hn hm (M.commutant.toStarSubalgebra.smul_mem hy _) hsmall Ω
  let x := (1/3:ℂ) • (((K:ℂ)⁻¹ • Y) Ω)
  have hx : Ultra.vector U (Ultra.act T W) = J x := by
    rw [← Ultra.operator_vector,hw]
    exact he
  have hg := compare hn ha hd hr hf hF hD hR hx W hW hε
    (h.mono fun i hi => hi _ (hb i) (hT i))
  have hs : (↑(3*K) : ℂ) • x = Y Ω := by
    unfold x
    rw [_root_.smul_apply,smul_smul,smul_smul,Complex.ofReal_mul,Complex.ofReal_ofNat]
    have hk : (K:ℂ) ≠ 0 := by exact_mod_cast hK.ne'
    rw [show 3 * (K:ℂ) * (1/3) * (K:ℂ)⁻¹ = 1 by field_simp,one_smul]
  rw [← hs,gain_smul _ _ _ (by positivity : 0 < 3*K),norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 3*K),mul_pow (3*K) ‖x‖]
  calc
    _ ≤ (3*K)^2 * (C * ‖x‖^2 + ε) := mul_le_mul_of_nonneg_left hg (sq_nonneg _)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Lift
