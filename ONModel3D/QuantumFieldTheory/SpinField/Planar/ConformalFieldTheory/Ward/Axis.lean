module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Definition
public import UniqueCFT.Conformal.DistributionParts
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Chart
import UniqueCFT.Conformal.Continuation
import UniqueCFT.Conformal.WardRotation
import UniqueCFT.Conformal.Converse
import UniqueCFT.Conformal.LowOrderInversion

/-! One time-direction Ward equation on one open patch for each ordered
component word. The scalar argument rotates spacetime coordinates only.
The labels on the slots stay fixed throughout analytic continuation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward

open Critical Critical.Interaction Scaling.FirstZero.Ball Filter QFTInfra.Foundation
open Critical.Rotation (throughWord throughWord_self)
open UniqueCFT (timeWardOperator)
open scoped ContDiff Topology

variable {n : ℕ} {K : Kernel 2} {Δ : ℝ}

/-- Each order and each choice of components may use its own separated patch. -/
def Germ (Δ : ℝ) (S : Config 2 n → ℝ) : Prop :=
  ∃ x : Config 2 n, Function.Injective x ∧ ∀ᶠ y in 𝓝 x, timeWardOperator Δ S y = 0

theorem Germ.everywhere {S : Config 2 n → ℝ} (hg : Germ Δ S)
    (ha : AnalyticOnNhd ℝ S {x | Function.Injective x}) :
    ∀ x, Function.Injective x → timeWardOperator Δ S x = 0 := by
  have he : UniqueCFT.wardOperator Δ (Pi.single 0 1) S = timeWardOperator Δ S := by
    funext x
    simp only [UniqueCFT.wardOperator, timeWardOperator, single_dotProduct, one_mul]
    rfl
  obtain ⟨x, hx, h⟩ := hg
  rw [← he] at h ⊢
  exact UniqueCFT.wardOperator_eq_zero_of_germ ha hx h

private theorem smooth (ha : Analytic K) (l : Fin n → Fin 2) :
    ContDiffOn ℝ ∞ (K n l) {x | Function.Injective x} :=
  fun x hx => (ha n l x hx).contDiffAt.contDiffWithinAt

/-- Integration of the infinitesimal equation gives the full inversion law.
No spin symmetry or parity assumption is needed. -/
theorem conformal (ha : Analytic K) (hs : Similar K Δ)
    (hg : ∀ n l, Germ Δ (K n l)) : Conformal K Δ := by
  intro n l x hx
  let c := throughWord (N := 2) l
  let F := fun m => K m (c m)
  have hsim : UniqueCFT.SimilarityCovariant Δ F := fun m => hs m (c m)
  have hsm (m) : ContDiffOn ℝ ∞ (F m) {y | Function.Injective y} :=
    smooth ha (c m)
  have ht : UniqueCFT.WardInDirection Δ F (Pi.single 0 1) := by
    intro m y hy
    simp only [single_dotProduct, one_mul]
    exact (hg m (c m)).everywhere (ha m (c m)) y hy
  have hw := UniqueCFT.ward_identity_of_time_axis ht hsm hsim
  refine ⟨hs n l x hx, ?_⟩
  have he : F n = K n l := congrArg (K n) (throughWord_self (N := 2) l)
  rw [← he]
  exact UniqueCFT.inversion_of_special hsim (hw.special_covariant hsm) x hx

private theorem of_inversion (ha : Analytic K) (hs : Similar K Δ) (l : Fin n → Fin 2)
    (hi : ∀ x : Config 2 n, Function.Injective x → (∀ i, x i ≠ 0) →
      K n l (fun i => (radius (x i) ^ 2)⁻¹ • x i) =
        (∏ i, radius (x i) ^ (2 * Δ)) * K n l x) : Germ Δ (K n l) := by
  let c := throughWord (N := 2) l
  let F := fun m => K m (c m)
  have hsim : UniqueCFT.SimilarityCovariant Δ F := fun m => hs m (c m)
  have he : F n = K n l := congrArg (K n) (throughWord_self (N := 2) l)
  have hinv : UniqueCFT.InversionAt Δ F n := by
    unfold UniqueCFT.InversionAt
    rw [he]
    exact hi
  obtain ⟨x, hx, _⟩ := UniqueCFT.isPathConnected_distinct_config n
  refine ⟨x, hx, ?_⟩
  filter_upwards [(UniqueCFT.isOpen_distinct_config n).mem_nhds hx] with y hy
  have hw := UniqueCFT.ward_of_inversion hsim hinv (smooth ha (c n)) y hy (Pi.single 0 1)
  simpa only [he, single_dotProduct, one_mul] using! hw

theorem of_conformal (ha : Analytic K) (hc : Conformal K Δ) (n : ℕ) (l : Fin n → Fin 2) :
    Germ Δ (K n l) :=
  of_inversion ha (fun m k x hx => (hc m k x hx).1) l (fun x hx => (hc n l x hx).2)

/-- At orders zero and two the similarity law alone supplies the Ward equation. -/
theorem of_low_order (ha : Analytic K) (hs : Similar K Δ) (l : Fin n → Fin 2)
    (hn : n = 0 ∨ n = 2) : Germ Δ (K n l) := by
  apply of_inversion ha hs l
  let c := throughWord (N := 2) l
  let F := fun m => K m (c m)
  have hsim : UniqueCFT.SimilarityCovariant Δ F := fun m => hs m (c m)
  have he : F n = K n l := congrArg (K n) (throughWord_self (N := 2) l)
  rw [← he]
  change UniqueCFT.InversionAt Δ F n
  rcases hn with h | h
  · rw [h]
    exact UniqueCFT.inversion_zero
  · rw [h]
    exact hsim.inversion_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward
end
