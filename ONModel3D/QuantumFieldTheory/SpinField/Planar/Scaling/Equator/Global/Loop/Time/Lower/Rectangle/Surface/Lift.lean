module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Surface.Weak
import Mathlib.Tactic.Positivity

/-! Exact local actions transfer uniform approximation of sampled vacuum
coefficients to weak membership in the physical algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Far

open Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open Light (Index Patch)
open Light.Ultra Light.Recover
open scoped Topology Matrix.Norms.L2Operator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : Ultrafilter ℕ} {V : Ultrafilter Index} {P : Patch} {M B : VonNeumannAlgebra H}
    {W : H →ₗᵢ[ℂ] Space V Light.Wave.Layer}

theorem localized_vector (hV : (V : Filter Index) ≤ Light.mesh U)
    (hP : ∀ᶠ p in V, P.bits p ⊆ Patch.total p) (hl : Localized V W P M)
    {A : H →L[ℂ] H} (hA : A ∈ M) (x : H) :
    ∃ X : operators Light.Wave.Layer,
      Light.Wave.On V P X ∧ operator V X (W x) = W (A x) := by
  let Q : Patch := fun _ _ => ∅
  have hd := digits_atTop hV
  have hf : ∀ᶠ p : Index in V, P p.1 p.2.1 ∪ Q p.1 p.2.1 ⊆ Plane.layer p.2.1 := by
    filter_upwards [hP, tendsto_atTop.mp hd 1] with p hp hk
    simp only [Q, Finset.union_empty]
    intro j hj
    have hm : (j,0) ∈ P.bits p :=
      Finset.mem_product.mpr ⟨hj, Finset.mem_range.mpr (Nat.succ_le_iff.mp hk)⟩
    exact (Finset.mem_product.mp (hp hm)).1
  let c := Light.Wave.coords P Q hf
  let d := westChart V P.space (P.remove Q).space (P.extra Q)
  have h := (hl.west hf).transport d (fun i => Light.Wave.rows ((P.remove Q).space i × P.extra Q i))
    (.of_forall fun i _ => westChart_rows V P.space (P.remove Q).space (P.extra Q) i)
  obtain ⟨X,_,hX,hm⟩ := of_exterior V (view d (view c W)) hd h {x} A hA
  let Y := Light.Wave.westSeq (P.remove Q).space (P.extra Q) X hX
  refine ⟨c.lift Y, Light.Wave.on_west P Q hf X hX, ?_⟩
  have hY : d.lift (rowSeq (fun i => (P.remove Q).space i × P.extra Q i) X hX) = Y :=
    west_lift V (P.remove Q).space (P.extra Q) X hX
  have he := transport_action d (view c W) _ (hm x (Finset.mem_singleton_self x))
  rw [hY] at he
  exact (transport_action c W Y he).1

theorem lift_mem (hV : (V : Filter Index) ≤ Light.mesh U)
    (hP : ∀ᶠ p in V, P.bits p ⊆ Patch.total p)
    {Ω : H} (hw : W Ω = vector V Light.Wave.state) (hc : Cyclic M Ω)
    (hd : Apart B M) (hl : Localized V W P M)
    {Y : operators Light.Wave.Layer} (hY : Remote V P Y)
    (hApprox : ∃ L : ℝ, ∀ ε : ℝ, 0 < ε → ∃ Z : operators Light.Wave.Layer,
      pullback W (operator V Z) ∈ B ∧ ‖pullback W (operator V Z)‖ ≤ L ∧
      ∀ X : operators Light.Wave.Layer, Light.Wave.On V P X → ∀ C : ℝ,
        (∀ p, ‖X.val p‖ ≤ C) →
        ‖inner ℂ (operator V X (vector V Light.Wave.state)) (operator V Z (vector V Light.Wave.state)) -
          inner ℂ (operator V X (vector V Light.Wave.state)) (operator V Y (vector V Light.Wave.state))‖ ≤ ε*C) :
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Far
end
