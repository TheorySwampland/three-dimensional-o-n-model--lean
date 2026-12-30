module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Mix.Reading
public import UniqueCFT.Entropy.WordCompression
public import UniqueCFT.Entropy.WordEntry

/-! Write two vectors as a single vector in the diagonal representation.
Strong recovery and all relative entropy readings of the individual
states are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Mix

open Filter MeasureTheory Set
open Level.Relative
open Read.Mix (direction norm_direction direction_unit direction_smul direction_tendsto expect_smul)
open Corner.Linear (cost FiniteAt Supported Recovers relative_spectral direction_read recovers)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N A B F P Q Z : VonNeumannAlgebra H} {x y z u v Ω : H} {p q s t : ℝ}

open Amplification (Space lift diag put put_norm put_apply inner_put_left diag_put diag_mul
  diag_star diag_mem lift_factor lift_mono decompose mem_lift)

abbrev DoubleSpace (H : Type*) [NormedAddCommGroup H] := Space (Fin 2) H
abbrev twice (M : VonNeumannAlgebra H) := lift (Fin 2) M
abbrev copy (x : H) := put (0:Fin 2) x
def pair (x y : H) : DoubleSpace H := copy x + put 1 y

variable {S : ℕ → VonNeumannAlgebra H}

omit [CompleteSpace H] in
theorem expect_copy (x : H) (a : H →L[ℂ] H) :
    expect (copy x) (diag (Fin 2) a) = expect x a := by
  rw [copy,expect_apply,inner_put_left,diag_put,put_apply,ite_eq_left rfl,expect_apply]

omit [CompleteSpace H] in
theorem expect_pair (x y : H) (a : H →L[ℂ] H) :
    expect (pair x y) (diag (Fin 2) a) = expect x a + expect y a := by
  simp [pair,copy,expect_apply,map_add,inner_add_left,inner_put_left,diag_put,put_apply]

omit [CompleteSpace H] in
theorem pair_sq (x y : H) : ‖pair x y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  have he := expect_pair x y 1
  have h : diag (Fin 2) (1 : H →L[ℂ] H) = 1 := by
    apply ContinuousLinearMap.ext
    exact fun _ => rfl
  rw [h,expect_apply,expect_apply,expect_apply,one_apply_eq_self,one_apply_eq_self,
    one_apply_eq_self,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at he
  exact_mod_cast he

omit [CompleteSpace H] in
theorem diag_pair (x y : H) (a : H →L[ℂ] H) :
    diag (Fin 2) a (pair x y) = pair (a x) (a y) := by
  rw [pair,copy,map_add,diag_put,diag_put]
  rfl

private theorem copy_score (M : VonNeumannAlgebra H) (x Ω : H) (t : ℝ) :
    score (twice M) (expect (copy x)) (expect (copy Ω)) t = score M (expect x) (expect Ω) t := by
  unfold score iSup
  refine congrArg sSup ?_
  ext r
  have he (a : H →L[ℂ] H) :
      2 * (expect (copy x) (diag (Fin 2) a)).re -
        (t * (expect (copy x) (star (diag (Fin 2) a) * diag (Fin 2) a)).re +
          (expect (copy Ω) (diag (Fin 2) a * star (diag (Fin 2) a))).re) =
      2 * (expect x a).re -
        (t * (expect x (star a * a)).re + (expect Ω (a * star a)).re) := by
    rw [← diag_star,← diag_mul,← diag_mul,expect_copy,expect_copy,expect_copy]
  constructor
  · rintro ⟨⟨_,⟨a,ha,rfl⟩⟩,rfl⟩
    exact ⟨⟨a,ha⟩,(he a).symm⟩
  · rintro ⟨a,rfl⟩
    exact ⟨⟨_,diag_mem _ a.property⟩,he a.val⟩

theorem reading_copy (M : VonNeumannAlgebra H) (x Ω : H) :
    reading (twice M) (copy x) (copy Ω) = reading M x Ω := by
  have he : direction (copy x) = copy (direction x) := by
    rw [direction,direction,copy,copy,put_norm,map_smul]
  rw [reading,reading,he,show ‖copy x‖ = ‖x‖ from put_norm _ _,cost,cost,relative,relative,
    funext (copy_score M (direction x) Ω)]

theorem support_copy (h : Supported M x Ω) : Supported (twice M) (copy x) (copy Ω) := by
  rintro _ ⟨a,ha,rfl⟩ hx
  rw [copy,diag_put] at hx ⊢
  have hn : a Ω = 0 := norm_eq_zero.mp ((put_norm (0:Fin 2) (a Ω)).symm.trans
    (norm_eq_zero.mpr hx))
  rw [h a ha hn,map_zero]

omit [CompleteSpace H] in
private theorem diag_tendsto {a : H →L[ℂ] H} {b : ℕ → H →L[ℂ] H}
    (h : ∀ x, Tendsto (fun n => b n x) atTop (𝓝 (a x))) (z : DoubleSpace H) :
    Tendsto (fun n => diag (Fin 2) (b n) z) atTop (𝓝 (diag (Fin 2) a z)) := by
  rw [decompose z]
  simp only [map_sum,diag_put]
  exact tendsto_finsetSum _ fun i _ => ((put i).continuous.tendsto _).comp (h _)

theorem recovers_twice (h : Matrices atTop S M) (x Ω : DoubleSpace H) :
    Recovers (fun n => twice (S n)) (twice M) x Ω := by
  refine ⟨fun n => lift_mono _ (h.subset n),?_⟩
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨b,_,hb,_,hh⟩ := h.recover a ha
  refine ⟨fun n => diag (Fin 2) (b n),fun n => diag_mem _ (hb n),
    diag_tendsto (fun z => (hh z).1) x,?_⟩
  simp only [← diag_star]
  exact diag_tendsto (fun z => (hh z).2) Ω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Mix
