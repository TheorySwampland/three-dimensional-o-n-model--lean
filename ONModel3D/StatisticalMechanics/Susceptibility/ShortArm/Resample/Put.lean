module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cut.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Split

/-! Resampling the translated box inside an arbitrary finite region.
The outside is represented by a full pattern, so the outer integration
still has its original product law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Resample

open Cut (cube emb take)
open PhaseDiagram (overwrite overwrite_at overwrite_outside integral_spinProduct_zero_of_overwrite)
open MeasureTheory

variable {N : ℕ+} {Λ : Finset Site} {z : Site} {r : ℕ}

theorem sum_cube (z : Site) (r : ℕ) (F : Site → ℝ) :
    ∑ x ∈ cube z r, F x = ∑ x ∈ box r, F (z + x) :=
  Finset.sum_image (fun _ _ _ _ he => add_left_cancel he)

def patch (hi : cube z r ⊆ Λ) : ↥(box r) ↪ ↥Λ :=
  ⟨emb hi, fun _ _ he => Subtype.ext (add_left_cancel (congrArg Subtype.val he))⟩

def put (hi : cube z r ⊆ Λ) (σ : Pattern N Λ) (τ : Pattern N (box r)) : Pattern N Λ :=
  overwrite (patch hi) σ τ

theorem put_in (hi : cube z r ⊆ Λ) (σ : Pattern N Λ) (τ : Pattern N (box r)) (x : ↥(box r)) :
    put hi σ τ (emb hi x) = τ x := overwrite_at (patch hi) σ τ x

theorem take_put (hi : cube z r ⊆ Λ) (σ : Pattern N Λ) (τ : Pattern N (box r)) :
    take hi (put hi σ τ) = τ := funext (put_in hi σ τ)

theorem put_out (hi : cube z r ⊆ Λ) (σ : Pattern N Λ) (τ : Pattern N (box r)) (x : ↥Λ)
    (hx : x.val ∉ cube z r) : put hi σ τ x = σ x := by
  apply overwrite_outside
  rintro ⟨y,rfl⟩
  exact hx (Finset.mem_image_of_mem _ y.property)

theorem axis_in (a : Fin N) (hi : cube z r ⊆ Λ) (σ : Pattern N Λ) (τ : Pattern N (box r))
    (x : Site) (hx : x ∈ box r) :
    Flag.axis a (put hi σ τ) (z + x) = Flag.axis a τ x := by
  have hm : z + x ∈ Λ := hi (Finset.mem_image_of_mem _ hx)
  simp only [Flag.axis, dite_eq_left hm, dite_eq_left hx]
  exact congrArg (fun s : Spin N => s.val a) (put_in hi σ τ ⟨x,hx⟩)

theorem axis_out (a : Fin N) (hi : cube z r ⊆ Λ) (σ : Pattern N Λ) (τ : Pattern N (box r))
    (x : Site) (hx : x ∉ cube z r) :
    Flag.axis a (put hi σ τ) x = Flag.axis a σ x := by
  by_cases hm : x ∈ Λ
  · simp only [Flag.axis, dite_eq_left hm, put_out hi σ τ ⟨x,hm⟩ hx]
  · simp only [Flag.axis, dite_eq_right hm]

theorem put_put (hi : cube z r ⊆ Λ) (σ : Pattern N Λ) (τ υ : Pattern N (box r)) :
    put hi (put hi σ τ) υ = put hi σ υ := by
  funext x
  by_cases hx : x ∈ Set.range (patch hi)
  · obtain ⟨y,rfl⟩ := hx
    exact (put_in hi _ _ y).trans (put_in hi _ _ y).symm
  · simp only [put, overwrite_outside _ _ _ hx]

theorem continuous_put (hi : cube z r ⊆ Λ) :
    Continuous fun p : Pattern N Λ × Pattern N (box r) => put hi p.1 p.2 := by
  refine continuous_pi fun x => ?_
  by_cases hx : x ∈ Set.range (patch hi)
  · obtain ⟨y,rfl⟩ := hx
    simp only [put, overwrite_at]
    exact (continuous_apply y).comp continuous_snd
  · simp only [put, overwrite_outside _ _ _ hx]
    exact (continuous_apply x).comp continuous_fst

theorem integral_put (hi : cube z r ⊆ Λ) {F : Pattern N Λ → ℝ} (hF : Continuous F) :
    (∫ σ, F σ ∂LeeYang.prior ↥Λ N) =
      ∫ σ, ∫ τ, F (put hi σ τ) ∂LeeYang.prior ↥(box r) N ∂LeeYang.prior ↥Λ N := by
  let G (σ : Pattern N Λ) := ∫ τ, F (put hi σ τ) ∂LeeYang.prior ↥(box r) N
  have hg : Continuous G := by
    refine continuous_parametric_integral_of_continuous (s := Set.univ) ?_ isCompact_univ
      |>.congr fun σ => by rw [setIntegral_univ]
    exact hF.comp (continuous_put hi)
  change _ = ∫ σ, G σ ∂LeeYang.prior ↥Λ N
  rw [← sub_eq_zero, ← integral_sub (hF.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine integral_spinProduct_zero_of_overwrite (patch hi)
    ((hF.sub hg).integrable_of_hasCompactSupport (.of_compactSpace _)) fun σ => ?_
  have h (τ : Pattern N (box r)) : G (put hi σ τ) = G σ := by simp only [G, put_put]
  change (∫ τ, F (put hi σ τ) - G (put hi σ τ) ∂LeeYang.prior ↥(box r) N) = 0
  have hc : Continuous fun τ => F (put hi σ τ) :=
    hF.comp ((continuous_put hi).comp (continuous_const.prodMk continuous_id))
  simp only [h]
  rw [integral_sub (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) (integrable_const _),
    integral_const, probReal_univ, one_smul]
  exact sub_self _

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Resample
end
