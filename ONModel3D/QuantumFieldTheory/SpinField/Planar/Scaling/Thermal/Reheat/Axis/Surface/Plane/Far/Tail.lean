module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Far.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Far.Tail
import Mathlib.Tactic.FieldSimp

/-! Localized vectors approximate distant outputs when
the two thermal patches have arbitrarily small information. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Far

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Length (Band)
open scoped Topology InnerProductSpace


variable (χ : ℕ → Band)

open Ultra Recover
open Lower.Far (weak_mem localized_vector pull_norm)
open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic Apart)
open scoped Matrix.Norms.L2Operator

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : Ultrafilter ℕ} {V : Ultrafilter Index} {P : Patch} {M B : VonNeumannAlgebra H}
    {W : H →ₗᵢ[ℂ] Space V Light.Wave.Layer}

theorem lift_mem (hV : (V : Filter Index) ≤ Light.mesh U)
    (hP : ∀ᶠ p in V, P.bits p ⊆ Light.Patch.total p)
    {Ω : H} (hw : W Ω = vector V (state χ)) (hc : Cyclic M Ω)
    (hd : Apart B M) (hl : Localized V W P M)
    {Y : operators Light.Wave.Layer} (hY : Remote V P Y)
    (hApprox : ∃ L : ℝ, ∀ ε : ℝ, 0 < ε → ∃ Z : operators Light.Wave.Layer,
      pullback W (operator V Z) ∈ B ∧ ‖pullback W (operator V Z)‖ ≤ L ∧
      ∀ X : operators Light.Wave.Layer, Light.Wave.On V P X → ∀ C : ℝ,
        (∀ p, ‖X.val p‖ ≤ C) →
        ‖inner ℂ (operator V X (vector V (state χ))) (operator V Z (vector V (state χ))) -
          inner ℂ (operator V X (vector V (state χ))) (operator V Y (vector V (state χ)))‖ ≤ ε*C) :
    pullback W (operator V Y) ∈ B := by
  classical
  obtain ⟨L,hL⟩ := hApprox
  let δ (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp only [δ]; positivity
  choose Z hZ hnorm htest using fun n => hL (δ n) (hδ n)
  refine weak_mem hc hd (hl Y hY) hZ hnorm ?_
  intro A hA
  obtain ⟨X,hX,hact⟩ := localized_vector hV hP hl hA Ω
  obtain ⟨C,hC⟩ := X.property
  have he (n : ℕ) :
      ‖inner ℂ (A Ω) (pullback W (operator V (Z n)) Ω) -
        inner ℂ (A Ω) (pullback W (operator V Y) Ω)‖ ≤ δ n * C := by
    rw [pullback_inner,pullback_inner]
    simpa only [← hw,hact] using htest n X hX C hC
  have hδ₀ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) he
  simpa only [zero_mul] using hδ₀.mul_const C

end

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : Ultrafilter ℕ} {V : Ultrafilter Index} {P : Patch} {M B : VonNeumannAlgebra H}
    {W : H →ₗᵢ[ℂ] Space V Light.Wave.Layer} {Ω : H}

/-- The full exterior can be tested using bounded shells whenever the distant
part has arbitrarily small mutual information with the measured patch. -/
theorem remote_mem (hV : (V : Filter Index) ≤ Light.mesh U)
    (hP : ∀ᶠ p : Index in V, P p.1 p.2.1 ⊆ Equator.Plane.layer p.2.1)
    (hw : W Ω = vector V (state χ)) (hc : Cyclic M Ω) (hd : Apart B M)
    (hl : Localized V W P M)
    (hs : ∀ η : ℝ, 0 < η → ∃ Q S : Patch,
      (∀ᶠ p : Index in V, Q p.1 p.2.1 ⊆ Equator.Plane.layer p.2.1 ∧ Surface.Patch.cost χ P Q p ≤ η) ∧
      (∀ p, S.bits p = Light.Patch.total p \ (P.bits p ∪ (P.remove Q).bits p)) ∧
      ∀ Z : operators Light.Wave.Layer, Light.Wave.On V S Z → pullback W (operator V Z) ∈ B)
    {Y : operators Light.Wave.Layer} (hY : Remote V P Y) :
    pullback W (operator V Y) ∈ B := by
  have hf : ∀ᶠ p in V, P.bits p ⊆ Light.Patch.total p :=
    hP.mono fun _ hp => Equator.Plane.block_mono le_rfl hp
  obtain ⟨L,hL⟩ := Y.property
  have hL₀ : 0 ≤ L := (norm_nonneg _).trans (hL (0,0,0))
  refine lift_mem χ hV hf hw hc hd hl hY ⟨L,?_⟩
  intro ε hε
  let δ := ε/(2*(L+1))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨Q,S,hQ,hS,hB⟩ := hs ((δ^2/4)^2/27) (by positivity)
  have he (p) : 2*δ*‖Y.val p‖ ≤ ε := by
    calc
      _ ≤ 2*δ*(L+1) := mul_le_mul_of_nonneg_left
        ((hL p).trans (le_add_of_nonneg_right zero_le_one)) (by positivity)
      _ = ε := by unfold δ; field_simp
  obtain ⟨Z,hZ,hn,happrox⟩ :=
    assemble χ (P := P) (Q := S) (V := V) (Y := Y) hL₀ hε.le (by
      filter_upwards [hP,hQ,hY] with p hp hq hy
      obtain ⟨Z,hz,hz',hv⟩ := finite_layer χ (P := P) (Q := Q) (p := p)
        (Finset.union_subset hp hq.1) (Y.val p) hy hδ.le hq.2 (he p) (hS p)
      exact ⟨Z,hz,hz'.trans (hL p),hv⟩)
  exact ⟨Z,hB Z hZ,(pull_norm W _).trans hn,happrox⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Far
end
