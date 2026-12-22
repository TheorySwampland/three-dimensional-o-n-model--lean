module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Mark.Pattern
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Linear
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Regroup

/-! Sum the common bond multiplicities. For any test of the finite
order data the scalar series is dominated by a constant multiple
of the pairing series. This gives one monotone linear map on all tests
of the marked sample, including the counts on every subcube. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Graph

open Bridge Bridge.Switch StatisticalMechanics.PhaseDiagram XY

variable {I E : Type} [Fintype I] [Fintype E]
local notation "B" => List (I × I)
local notation "Test" => Sample → ℝ

private theorem bounded_sum (g : Bridge.Graph I E) {F G : B → ℝ} {a : ℝ}
    (hm : Mass g g.coupling G a) (h₀ : ∀ k, 0 ≤ F k) (h : ∀ k, F k ≤ G k) :
    ∃ b : ℝ, Mass g g.coupling F b := by
  let c (H : B → ℝ) (n : ℕ) :=
    (n.factorial:ℝ)⁻¹ * layer g g.coupling H n [] / partition g.charge g.coupling 1 ^ 2
  have hlo (n : ℕ) : 0 ≤ c F n :=
    div_nonneg (mul_nonneg (by positivity) (layer_nonneg g g.nonneg h₀ n [])) (sq_nonneg _)
  have hup (n : ℕ) : c F n ≤ c G n :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (layer_mono g g.nonneg h n []) (by positivity)) (sq_nonneg _)
  have hs : Summable (c G) := HasSum.summable hm
  exact ⟨_,(Summable.of_nonneg_of_le hlo hup hs).hasSum⟩

theorem integrate (g : Bridge.Graph I E) (loc : I ↪ Site) (e : Fin 4 → Site)
    (A : B → (Test) →ₗ[ℝ] ℝ) {z : ℝ} (hm : Mass g g.coupling (fun k => A k 1) z)
    (hp : ∀ k, Monotone (A k)) :
    ∃ W : (Test) →ₗ[ℝ] ℝ, Monotone W ∧ W 1 = z ∧
      ∀ F, Mass g g.coupling (fun k => A k (F ∘ Mark.representative loc e)) (W F) := by
  have hex (F : Test) : ∃ y : ℝ, Mass g g.coupling
      (fun k => A k (F ∘ Mark.representative loc e)) y := by
    obtain ⟨C,_,hC⟩ := Mark.representative_bound loc e F
    let H := F ∘ Mark.representative loc e
    have h (k) : -(C * A k 1) ≤ A k H ∧ A k H ≤ C * A k 1 := by
      have h₁ : (-C) • (1 : Test) ≤ H := fun s => by
        simpa only [Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one] using! (abs_le.mp (hC s)).1
      have h₂ : H ≤ C • (1 : Test) := fun s => by
        simpa only [Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one] using! (abs_le.mp (hC s)).2
      simpa only [map_smul,smul_eq_mul,neg_mul] using And.intro (hp k h₁) (hp k h₂)
    obtain ⟨b,hb⟩ := bounded_sum g (F := fun k => A k H + C * A k 1)
      (hm.const_mul (2*C)) (fun k => by linarith only [(h k).1])
      (fun k => by linarith only [(h k).2])
    exact ⟨_,(hb.sub (hm.const_mul C)).congr fun k => add_sub_cancel_right _ _⟩
  choose f hf using hex
  let W : (Test) →ₗ[ℝ] ℝ :=
    { toFun := f
      map_add' := fun F G => (hf _).unique (((hf F).add (hf G)).congr fun k =>
        (map_add (A k) _ _).symm)
      map_smul' := fun c F => by
        rw [RingHom.id_apply,smul_eq_mul]
        exact (hf _).unique (((hf F).const_mul c).congr fun k => (map_smul (A k) c _).symm) }
  refine ⟨W,?_,(hf 1).unique hm,hf⟩
  intro F G h
  exact (hf F).mono (hf G) g.nonneg fun k => hp k fun s => h _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Graph
