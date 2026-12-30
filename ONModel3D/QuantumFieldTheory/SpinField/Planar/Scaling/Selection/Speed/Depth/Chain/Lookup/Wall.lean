module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Mask.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Coin.Pair.Result
import Mathlib.Tactic.Linarith

/-! Compare two rows in the original state, at any prescribed
contraction rate. The tolerance for the one-row approximation is chosen
after the auxiliary tests but before the block width. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Wall

open MeasureTheory StatisticalMechanics Filter Critical NonGaussian
open Recovery.Letter Recovery.Layer.Match Recovery.Letter.Restart
open Recovery.Letter.Restart.Mask (comparison)
open Recovery.Layer.Band.Tree (combine one)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (center)
open UniqueCFT.Report (Law)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {A : Type} [Fintype A]

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Sphere (remainder)
open Normalize (Slot)
open Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)

variable {I : Type} [Fintype I] {M K b₀ b₁ a₀ : ℝ}

theorem step (hν : IsFreeBoundaryState betaChi ν)
    (ψ : RealTest) (f : I → RealTest) (e : Tag.Gain) (R : Tag.Vector I → Law A) (freq : ℝ)
    (hT : Draw.Stable (Tag.channel e R freq) K) (hM : 0 < M)
    (hb₀ : 0 < b₀) (hb₁ : b₀ ≤ b₁) (ha₀ : 0 < a₀)
    {Δ θ : ℝ} (hΔ : Δ < 3/4) (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ∀ J : Type, ∀ [Fintype J], ∀ g : J → RealTest,
      let F := Normalize.table J t (Tag.channel e R freq)
      ∀ L ≥ (0:ℝ), (∀ a, Noise.Control (fun x => (F x).mass a) L ∧
        ∀ x, ‖fderiv ℝ (fun y => (F y).mass a) x‖ ≤ L) →
      ∃ H ε τ : ℝ, 0 < H ∧ 0 < ε ∧ 0 < τ ∧
      ∀ {U : (Tag.Slot I J → ℝ) → Law (A × Tag.Bits)} {B : ℝ},
      (∀ a, Noise.Control (fun x => (U x).mass a) B) →
      (∀ a x, ‖fderiv ℝ (fun y => (U y).mass a) x‖ ≤ Fintype.card (Tag.Slot I J)*L) →
      (∀ x, ‖x‖ ≤ H → ∀ a, ‖fderiv ℝ (fun y => (U y).mass a) x -
        fderiv ℝ (fun y => (F y).mass a) x‖ ≤ ε) →
      ∃ ξ : ℝ, 0 < ξ ∧
      ∀ᶠ m : ℕ in atTop, let z := (width m:ℝ)^Δ
      ∀ {S : LatticeFamily} {l : Filter ℕ} [l.NeBot]
        {D : ℕ → ℕ} {μ : FieldLaw 2} {P Q : ∀ k, Sensor (A × Tag.Bits) 0 (D k)}
        {X Y : Fin 2 → Sphere.Row} {ρ : ℝ},
      IsRawField S → Tendsto (fun k => law ν S (Pack.boxUnit hν) (Bump.mesh (D k))) l (𝓝 μ) →
      (∀ j, Sphere.Visit ν S l D (fun k => Tag.average (P k) j) (X j)) →
      (∀ k, Tag.Aligned (D k) (P k).read) →
      (∀ j, Sphere.Visit ν S l D (fun k => Tag.average (Q k) j) (Y j)) →
      (∀ k, Tag.Aligned (D k) (Q k).read) → a₀ ≤ ρ →
      (ρ-1)^2 ≤ M * Sphere.Row.pair μ (remainder (X 0) (Y 0) 1) (remainder (X 0) (Y 0) 1) →
      (∀ d : Slot (Option I × Fin 2) J,
        (∫ ω, (∑ i ∈ box m, Mask.coefficient m (Tag.menu ψ f) g d i *
          (z * ((remainder (X 0) (Y 0) ρ).translate Δ (embed i)).apply ω))^2 ∂μ.toMeasure) ≤
        ξ * Sphere.Row.pair μ (remainder (X 0) (Y 0) 1) (remainder (X 0) (Y 0) 1)) →
      (∀ᶠ k in l, Stair.Accurate ν ν 0 (combine m (D k)) g 0 t ∧
        ∃ b ∈ Set.Icc b₀ b₁, (∫ σ, ‖b⁻¹ • Mask.vector ψ f g m z (Q k) 0 σ -
          Stair.total ν 0 (combine m (D k)) (Tag.menu ψ f) g Prod.snd 0 σ‖^2 ∂ν.toMeasure) ≤ τ) →
      (∀ k i, (∫ σ, ((P k).distance (Q k) i σ)^2 ∂ν.toMeasure) =
        ∫ σ, ((P k).distance (Q k) 0 σ)^2 ∂ν.toMeasure) →
      ∀ η : ℝ, 0 < η → ∀ᶠ k in l,
        let H := Lookup.update ψ f g m z U
        (∫ σ, ((one (P k) m H).output.distance (one (Q k) m H).output 0 σ)^2 ∂ν.toMeasure) ≤
          (∫ σ, ((P k).distance (Q k) 0 σ)^2 ∂ν.toMeasure) * θ + η := by
  obtain ⟨U,_,hU⟩ := Stair.main_bound hν (Tag.menu ψ f)
  let lo := min b₀ (a₀*b₀)
  have hlo : 0 < lo := lt_min hb₀ (mul_pos ha₀ hb₀)
  obtain ⟨t₀,ht₀,h⟩ := Normalize.Coin.Pair.step hT hlo (b₁^2*M) U b₁
    (by positivity : 0 < θ/4)
  refine ⟨t₀,ht₀,?_⟩
  intro t ht ht' J _ g F L hL hF
  obtain ⟨V,hV,hfour⟩ := Normalize.Coin.Pair.fourth hν (Tag.menu ψ f) g Prod.snd
  obtain ⟨H,ε,τ,hH,hε,hτ,_,hpair⟩ := h t ht ht' J hL hV hF
  refine ⟨H,ε,τ,hH,hε,hτ,?_⟩
  intro U' B hu hder hnear
  obtain ⟨δ,hδ,hs⟩ := hpair hu hder hnear
  let N : ℝ := Fintype.card (Slot (Option I × Fin 2) J)
  let ξ := δ / (N + 1)
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have hξ : 0 < ξ := div_pos hδ (by positivity)
  have hξ' : N * ξ ≤ δ := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hξ.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  refine ⟨ξ,hξ,?_⟩
  obtain ⟨W,hw⟩ := Stair.weights (Tag.menu ψ f) g
  filter_upwards [Noise.step hΔ hu W (half_pos hθ)] with m hm
  intro z S l _ D μ P Q X Y ρ hS hl hP hp hQ hq hρ he hw' ha hdist η hη
  filter_upwards [ha,comparison ψ f g m z Δ hν hS hl hP hp hQ hq hM hξ he hw' hη]
    with k hk hc
  obtain ⟨ha',b,hb,hb'⟩ := hk
  let E := ∫ σ, ((P k).distance (Q k) 0 σ)^2 ∂ν.toMeasure
  have hd : 0 < E + η := add_pos_of_nonneg_of_pos (integral_nonneg fun _ => sq_nonneg _) hη
  have hbpos := hb₀.trans_le hb.1
  let X' := Mask.vector ψ f g m z (P k) 0
  let Y' := Mask.vector ψ f g m z (Q k) 0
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
  have hrad := hs (π := ν) (X := X') (Y := fun σ => b⁻¹ • Y' σ) (Z := Z)
    ((min_le_right _ _).trans (mul_le_mul hρ hb.1 hb₀.le (ha₀.trans_le hρ).le))
    ((min_le_left _ _).trans hb.1) hb.2 he' hx ((continuous_const (y := b⁻¹)).smul hy) hz
    (hU (FreeExterior.full hν _) g Prod.snd) (hfour (FreeExterior.full hν _)) ha' hb'
  simp only [smul_smul,mul_inv_cancel_right₀ hbpos.ne',mul_inv_cancel₀ hbpos.ne',one_smul,
    Real.sq_sqrt hd.le] at hrad
  have hcost := hrad (hc.2.trans (show N * (ξ * (E + η)) ≤ δ * (E + η) from by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hξ' hd.le))
  let w := Mask.coefficient m (Tag.menu ψ f) g
  have hbnd (d) (i) (hi : i ∈ box m) :
      |w d i| ≤ W / (width m:ℝ)^3 := by
    have hj := hw m d i hi
    exact le_trans (show |w d i| ≤ |Stair.coefficient m (Tag.menu ψ f) g d i| from by
      unfold w Mask.coefficient Mask.weight
      split
      · rw [abs_zero]; exact abs_nonneg _
      exact le_rfl) hj
  have hdis (i) : (∫ σ, ((P k).distance (Q k) i σ)^2 ∂ν.toMeasure) ≤
      (Real.sqrt (E+η))^2 := by
    rw [Real.sq_sqrt hd.le,hdist]
    exact le_add_of_nonneg_right hη.le
  have hnoise := hm hbnd (hp k).vector.continuous (hq k).vector.continuous
    (hp k).marker (hq k).marker hdis (Stair.color J Prod.snd) 0
  refine hnoise.trans ?_
  rw [Real.sq_sqrt hd.le]
  exact (add_le_add (mul_le_mul_of_nonneg_left hcost zero_le_two) le_rfl).trans (by
    change 2*(θ/4*(E+η)) + θ/2*(E+η) ≤ E*θ+η
    linarith only [mul_le_mul_of_nonneg_right hθ' hη.le])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Wall
