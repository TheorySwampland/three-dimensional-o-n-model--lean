module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Slab.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Slabs of the free state which are symmetric in their middle plane and
can be glued up to errors bounded in mean square. Every average over
positions in a range comparable to the thickness has covariances bounded
below at all shifts along the axis. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Slab

open MeasureTheory StatisticalMechanics NonGaussian
open Stress.Fixed.Construction.Mesh.Rotation.Spectrum
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped InnerProductSpace
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {t : Fin 3} {s : ℕ} {F : ℕ → C(Ω,ℝ)} {E : ℝ}

private theorem move_turn (n : ℤ) (σ : Ω) : move (along t n) (turn t σ) = turn t (move (along t (-n)) σ) := by
  funext x
  change σ (axisReflection t 0 (along t n + x)) = σ (along t (-n) + axisReflection t 0 x)
  refine congrArg σ (funext fun j => ?_)
  by_cases h : j = t <;> simp [axisReflection,along,h]
  ring

private theorem move_cancel (n : ℤ) (σ : Ω) : move (along t n) (move (along t (-n)) σ) = σ := by
  rw [move_move,← along_add,neg_add_cancel]
  funext x
  refine congrArg σ ?_
  simp [along]

private theorem half_move {X : C(Ω,ℝ)} (h : Half t X) (n : ℕ) : Half t (X.comp (move (along t n))) := by
  classical
  obtain ⟨S,hS,hX⟩ := h
  refine ⟨S.image (along t n + ·),fun x hx => ?_,fun σ τ he => hX fun x hx => he _ (Finset.mem_image_of_mem _ hx)⟩
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  have := hS y hy
  simp only [Pi.add_apply,along_time]
  omega

private theorem half_sub {X Y : C(Ω,ℝ)} (hX : Half t X) (hY : Half t Y) : Half t (X-Y) := by
  classical
  obtain ⟨S,hS,hX⟩ := hX
  obtain ⟨T,hT,hY⟩ := hY
  refine ⟨S ∪ T,fun x hx => (Finset.mem_union.mp hx).elim (hS x) (hT x),fun σ τ he => ?_⟩
  exact congrArg₂ (· - ·) (hX fun x hx => he x (Finset.mem_union_left T hx))
    (hY fun x hx => he x (Finset.mem_union_right S hx))

theorem reading_lower (hν : IsFreeBoundaryState betaChi ν) (hs : 2 ≤ s)
    (hread : ∀ l, s ≤ l → l ≤ 5*s → Half t (F l))
    (hsym : ∀ l, s ≤ l → l ≤ 5*s → ∀ σ, F l (turn t (move (along t l) σ)) = F l σ)
    (hglue : ∀ a b, s ≤ a → s ≤ b → a+b ≤ 8*s →
      size ν (F (a+b) - F a - (F b).comp (move (along t a))) ≤ E)
    {I : Type*} [Fintype I] {w : I → ℝ} {p : I → ℤ} {b : ℤ} (hw : ∀ i, 0 ≤ w i) (h1 : (∑ i, w i) = 1)
    (hp : ∀ i, b ≤ p i ∧ p i ≤ b+4*s) {X : C(Ω,ℝ)}
    (hX : size ν (X - ∑ i, w i • (F s).comp (move (along t (p i)))) ≤ E) (n : ℤ) :
    -(10^10 * (E * (size ν X+E))) ≤ ∫ σ, X σ * X (move (along t n) σ) ∂ν.toMeasure := by
  let U := evolve hν t
  let h (l : ℕ) := cls ν (F l)
  have hU (m : ℤ) (Y : C(Ω,ℝ)) : U m (cls ν Y) = cls ν (Y.comp (move (along t m))) := evolve_cls hν m Y
  have g : Glued U h s E := by
    refine ⟨evolve_zero hν,evolve_add hν,fun a b ha hb hab => ?_⟩
    rw [hU,← map_sub,← map_sub,norm_cls]
    exact hglue a b ha hb hab
  let D (l : ℕ) := F (s+l) - (F s).comp (move (along t l))
  have hD (l : ℕ) : upper U h s l = cls ν (D l) := by rw [upper,hU,← map_sub]
  have hlow (l : ℕ) : lower U h s l = cls ν ((F (s+l) - F s).comp (move (along t (-s)))) := by
    rw [lower,← map_sub,hU]
  have hhalf (l : ℕ) (hl : l ≤ 4*s) : Half t (D l) :=
    half_sub (hread _ (by omega) (by omega)) (half_move (hread s le_rfl (by omega)) l)
  have hsep : Glued.Separated U h s E := by
    intro a b ha hb m
    have key := cocycle_lower hν (show 1 ≤ s by omega) hhalf (E := 4*E) (fun a b hab => by
      have h' := g.upper_add hab
      rwa [hD,hD,hD,hU,← map_sub,← map_sub,norm_cls] at h') ha hb m
    have hturn (σ : Ω) : D a (turn t σ) = (F (s+a) - F s) (move (along t (-s)) (move (along t (-(a:ℤ))) σ)) := by
      have e₁ : F (s+a) (turn t σ) = F (s+a) (move (along t (-s)) (move (along t (-(a:ℤ))) σ)) := by
        have h' := hsym (s+a) (by omega) (by omega) (move (along t (-((s+a : ℕ):ℤ))) σ)
        rw [move_cancel] at h'
        rw [h',move_move,← along_add]
        push_cast
        rw [neg_add_rev]
      have e₂ : F s (move (along t a) (turn t σ)) = F s (move (along t (-s)) (move (along t (-(a:ℤ))) σ)) := by
        rw [move_turn]
        have h' := hsym s le_rfl (by omega) (move (along t (-(s:ℤ))) (move (along t (-(a:ℤ))) σ))
        rwa [move_cancel] at h'
      change F (s+a) (turn t σ) - F s (move (along t a) (turn t σ)) = _
      rw [e₁,e₂]
      rfl
    have hint : pairing ν t (D a) ((D b).comp (move (along t m))) =
        ⟪lower U h s a,U (a+m) (upper U h s b)⟫_ℝ := by
      rw [hlow,hD,hU,inner_cls]
      let Z : C(Ω,ℝ) := (F (s+a) - F s).comp (move (along t (-s))) * (D b).comp (move (along t (a+m)))
      have hz := integral_map (preserving hν (along t (-(a:ℤ)))).aemeasurable
        Z.continuous.aestronglyMeasurable (μ := ν.toMeasure)
      rw [(preserving hν (along t (-(a:ℤ)))).map_eq] at hz
      refine Eq.trans ?_ hz.symm
      refine integral_congr_ae (.of_forall fun σ => ?_)
      change D a (turn t σ) * D b (move (along t m) σ) = (F (s+a) - F s) (move (along t (-s)) (move (along t (-(a:ℤ))) σ)) *
        D b (move (along t (a+m)) (move (along t (-(a:ℤ))) σ))
      have hm : move (along t (a+m)) (move (along t (-(a:ℤ))) σ) = move (along t m) σ := by
        rw [move_move,← along_add,neg_add_cancel_left]
      rw [hturn,hm]
    rw [hint] at key
    rw [hD,norm_cls]
    refine le_trans (le_of_eq ?_) key
    ring
  have hx : ‖cls ν X - ∑ i, w i • U (p i) (h s)‖ ≤ E := by
    have e : (∑ i, w i • U (p i) (h s)) = cls ν (∑ i, w i • (F s).comp (move (along t (p i)))) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul,hU]
    rw [e,← map_sub,norm_cls]
    exact hX
  have key := g.average hsep hs hw h1 hp hx n
  rwa [norm_cls,hU,inner_cls] at key

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Slab
