module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Ideal.Comparison
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Radial.Step

/-! Use the response ratio to compare the two conditional magnetic
means in the same radial chart. The cut-off precedes the choice of
auxiliary tests. Only the subsequent error tolerance sees their number. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Ideal

open MeasureTheory StatisticalMechanics Filter Critical NonGaussian Scaling Layer.Match
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (center)
open UniqueCFT.Report (Law)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {A : Type} [Fintype A]

open Layer.Band.Tree (combine)
open Sphere (remainder)
open Normalize (Slot)
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)

variable {I : Type} [Fintype I] {M K b₀ b₁ a₀ : ℝ}

theorem step (hν : IsFreeBoundaryState betaChi ν)
    (ψ : RealTest) (f : I → RealTest) (e : Tag.Gain) (R : Tag.Vector I → Law A) (freq : ℝ)
    (hT : Draw.Stable (Tag.channel e R freq) K) (hM : 0 < M)
    (hb₀ : 0 < b₀) (hb₁ : b₀ ≤ b₁) (ha₀ : 0 < a₀) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ∀ J : Type, ∀ [Fintype J], ∀ g : J → RealTest, ∃ ξ : ℝ, 0 < ξ ∧
      ∀ {m : ℕ} {z Δ : ℝ} {S : LatticeFamily} {l : Filter ℕ} [l.NeBot]
        {D : ℕ → ℕ} {μ : FieldLaw 2} {P Q : ∀ k, Sensor (A × Tag.Bits) 0 (D k)}
        {X Y : Fin 2 → Sphere.Row} {ρ : ℝ},
      IsRawField S → Tendsto (fun k => law ν S (Pack.boxUnit hν) (Bump.mesh (D k))) l (𝓝 μ) →
      (∀ j, Sphere.Visit ν S l D (fun k => Tag.average (P k) j) (X j)) →
      (∀ k, Tag.Aligned (D k) (P k).read) →
      (∀ j, Sphere.Visit ν S l D (fun k => Tag.average (Q k) j) (Y j)) →
      (∀ k, Tag.Aligned (D k) (Q k).read) → a₀ ≤ ρ →
      (ρ-1)^2 ≤ M * Sphere.Row.pair μ (remainder (X 0) (Y 0) 1) (remainder (X 0) (Y 0) 1) →
      (∀ d : Slot (Option I × Fin 2) J,
        (∫ ω, (∑ i ∈ box m, Stair.coefficient m (Tag.menu ψ f) g d i *
          (z * ((remainder (X 0) (Y 0) ρ).translate Δ (embed i)).apply ω))^2 ∂μ.toMeasure) ≤
        ξ * Sphere.Row.pair μ (remainder (X 0) (Y 0) 1) (remainder (X 0) (Y 0) 1)) →
      (∀ᶠ k in l, Stair.Accurate ν ν 0 (combine m (D k)) g 0 t ∧
        ∃ b ∈ Set.Icc b₀ b₁, (∫ σ, ‖b⁻¹ • Noise.vector ψ f g m z (Q k) 0 σ -
          Stair.total ν 0 (combine m (D k)) (Tag.menu ψ f) g Prod.snd 0 σ‖^2 ∂ν.toMeasure) ≤ (t^2)^2) →
      ∀ η : ℝ, 0 < η → ∀ᶠ k in l,
        (∫ σ, (Noise.idealGap ψ f R e freq g m z t (P k) (Q k) 0 σ)^2 ∂ν.toMeasure) ≤
          (∫ σ, ((P k).distance (Q k) 0 σ)^2 ∂ν.toMeasure)/16 + η := by
  obtain ⟨U,_,hU⟩ := Stair.main_bound hν (Tag.menu ψ f)
  let lo := min b₀ (a₀*b₀)
  have hlo : 0 < lo := lt_min hb₀ (mul_pos ha₀ hb₀)
  obtain ⟨t₀,ht₀,h⟩ := Normalize.Radial.step hT hlo (b₁^2*M) U
  refine ⟨t₀,ht₀,?_⟩
  intro t ht ht' J _ g
  obtain ⟨δ,hδ,hs⟩ := h t ht ht' J
  let N : ℝ := Fintype.card (Slot (Option I × Fin 2) J)
  let ξ := δ / (N + 1)
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have hξ : 0 < ξ := div_pos hδ (by positivity)
  have hξ' : N * ξ ≤ δ := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hξ.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  refine ⟨ξ,hξ,?_⟩
  intro m z Δ S l _ D μ P Q X Y ρ hS hl hP hp hQ hq hρ he hw ha η hη
  filter_upwards [ha,comparison ψ f g m z Δ hν hS hl hP hp hQ hq hM hξ he hw hη]
    with k hk hc
  obtain ⟨ha',b,hb,hb'⟩ := hk
  let E := ∫ σ, ((P k).distance (Q k) 0 σ)^2 ∂ν.toMeasure
  have hd : 0 < E + η := add_pos_of_nonneg_of_pos (integral_nonneg fun _ => sq_nonneg _) hη
  have hbpos := hb₀.trans_le hb.1
  let X' := Noise.vector ψ f g m z (P k) 0
  let Y' := Noise.vector ψ f g m z (Q k) 0
  let Z := Stair.total ν 0 (combine m (D k)) (Tag.menu ψ f) g Prod.snd 0
  have hx : Continuous X' := Noise.average_continuous (hp k).vector.continuous ..
  have hy : Continuous Y' := Noise.average_continuous (hq k).vector.continuous ..
  have hz : Continuous Z := Stair.continuous_readings ..
  have he' : (ρ*b-b)^2 ≤ b₁^2*M*(Real.sqrt (E+η))^2 := by
    rw [Real.sq_sqrt hd.le,← sub_one_mul,mul_pow,mul_comm ((ρ-1)^2),mul_assoc (b₁^2)]
    have hb2 : b^2 ≤ b₁^2 := by
      rw [sq_le_sq,abs_of_pos hbpos,abs_of_pos (hb₀.trans_le hb₁)]
      exact hb.2
    exact mul_le_mul hb2 hc.1 (sq_nonneg _) (sq_nonneg _)
  have hu := hs (π := ν) (X := X') (Y := fun σ => b⁻¹ • Y' σ) (Z := Z)
    ((min_le_right _ _).trans (mul_le_mul hρ hb.1 hb₀.le (ha₀.trans_le hρ).le))
    ((min_le_left _ _).trans hb.1) he' hx ((continuous_const (y := b⁻¹)).smul hy) hz
    (hU (FreeExterior.full hν _) g Prod.snd) ha' hb'
  simp only [smul_smul,mul_inv_cancel_right₀ hbpos.ne',mul_inv_cancel₀ hbpos.ne',one_smul,
    Real.sq_sqrt hd.le] at hu
  refine (hu (hc.2.trans ?_)).trans ?_
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hξ' hd.le
  change (E + η) / 16 ≤ E / 16 + η
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Ideal
end
