module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Ultra.Normalize
import Mathlib.Tactic.Linarith

/-! A one-sided passage for a homogeneous difference. The
conditioning algebra needs both sides of recovery. The enlarged
partner only needs recovery from the inside. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Lift

open Filter Mix Strong Equator.Loop.Time.Light
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.Amplification
open scoped Topology

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)] {U : Ultrafilter ι}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : H →ₗᵢ[ℂ] Ultra.Space U E} {A D R F : VonNeumannAlgebra H}
    {a b c : ∀ i, VonNeumannAlgebra (E i)} {x : H} {X : Ultra.sections E} {C ε : ℝ}

theorem compare {n : ι → ℕ} (hn : Tendsto n U atTop) (ha : Local J A a)
    (hd : Matches J D b) (hr : Local J R c)
    (hf : Factor F) (hF : F ≤ A) (hD : Apart D F) (hR : Apart R F)
    (hX : Ultra.vector U X = J x) (Ω : Ultra.sections E) (hΩ : ∀ i, ‖Ω.val i‖ = 1) (hε : 0 ≤ ε)
    (h : ∀ᶠ i in U, ∀ (d : ℕ) [NeZero d] (u : Open.Device d (E i)), u.val ∈ ampli (Fin d) (a i) →
      Open.score u (X.val i) (c i) - Open.score u (X.val i) (b i) ≤ C * ‖X.val i‖^2 + ε) :
    gain F D R x ≤ C * ‖x‖^2 + ε := by
  by_cases hx : x = 0
  · simpa [hx,gain_zero] using hε
  obtain ⟨d,hd',⟨e⟩⟩ := hf
  let _ : NeZero d := ⟨hd'⟩
  obtain ⟨W,hw,h₁,h₂⟩ := normalized hX hx Ω hΩ
  have h₀ := norm_direction hx
  obtain ⟨u,hu,he⟩ := ha.exchange_section hn hw e hF
  let Y := Ultra.act (unitaryFamily u) (putSection (0 : Fin d) W)
  let y := motion (swap e) (put 0 (direction x))
  have hy : ‖y‖ = 1 := by unfold y; rw [LinearIsometryEquiv.norm_map,put_norm,h₀]
  have hY : Ultra.vector U Y = amplify (Fin d) hn J y := he
  have hZ (i) : ‖Y.val i‖ = 1 := by
    change ‖(u i).val (put 0 (W.val i))‖ = 1
    rw [Unitary.norm_map,put_norm,h₁]
  have ht := hd.inside.auxiliary_limit hn hd.outside h₀ h₁ hY hy hZ
  have hm := (Ultra.norm_vector U X).pow 2
  rw [hX,J.norm_map] at hm
  rw [gain,value,value,← mul_sub,← exchange_info 0 e h₀ hR,← exchange_info 0 e h₀ hD]
  let r := mutualInfo y (ancilla (Fin d) H) (Amplification.lift (Fin d) R)
  have hh : Tendsto (fun z : ℝ => z) (𝓝[<] r) (𝓝 r) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ((hh.sub_const _).const_mul _) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hl := hr.auxiliary_lower hn h₀ h₁ hY hy hZ (show z < r from hz)
  refine le_of_tendsto_of_tendsto (hm.mul (ht.const_sub z)) ((hm.const_mul C).add_const ε) ?_
  filter_upwards [hl,h,h₂] with i hi hi' he'
  have hv := hi' d (u i) (hu i)
  rw [Open.score,Open.score,← mul_sub,← he'] at hv
  refine le_trans ?_ hv
  exact mul_le_mul_of_nonneg_left (sub_le_sub hi.le le_rfl) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Lift
