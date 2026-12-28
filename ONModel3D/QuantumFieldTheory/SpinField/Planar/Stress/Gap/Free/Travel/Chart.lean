module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Reading.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Orthogonal

/-!
# Finite transformation of the magnetic group in the two-point chart

The two arbitrary source labels stay in physical coordinates. For the
pure spin group the conformal law cancels every chart weight and the
whole dilation factor.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading

open Filter MeasureTheory
open Critical NonGaussian Scaling QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_vanishing)
open Tier (Space basis)
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {m k : ℕ} {ι E : Type} {ρ : E → ι} {σ : Fin 2 → ι}
    {Y : ι → PointSource n} {H : PointSource.Collection ι} {l : Fin m → Fin 2}
    {x y : E} {a : Fin m → Space} {Δ : ℝ}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

namespace Cluster

open Motion EuclideanGeometry

local notation "p₀" => basis 2

theorem radius_ofLp (v : Space) : Critical.Interaction.radius v.ofLp = ‖v‖ := by
  simp [Critical.Interaction.radius, EuclideanSpace.norm_eq]

private theorem mirror (v : Space) :
    (cubeMatrix (Equiv.refl _) ![true,true,false]).mulVec v.ofLp =
      -(Tier.turn p₀ v).ofLp := by
  rw [Tier.turn_formula (Tier.basis_unit _)]
  funext i
  fin_cases i <;>
    simp [Tier.basis,EuclideanSpace.inner_single_left,
      Matrix.mulVec,dotProduct,cubeMatrix,direction]

theorem similarity (h : Critical.Interaction.Conformal K Δ) (l : Fin m → Fin 2)
    (ha : Function.Injective a) (v : Space) {s : ℝ} (hs : 0 < s) :
    K m l (WithLp.ofLp ∘ fun i => v + s • a i) =
      s ^ (-(m:ℝ) * Δ) * K m l (WithLp.ofLp ∘ a) := by
  have he := (h _ l _ ((WithLp.ofLp_injective 2).comp ha)).1 1 v.ofLp s (by simp) hs
  simp only [Matrix.one_mulVec,Function.comp_apply] at he
  refine Eq.trans (congrArg (K m l) ?_) he
  funext i
  rw [add_comm]
  rfl

theorem chart (h : Critical.Interaction.Conformal K Δ) (l : Fin m → Fin 2)
    (ha : Function.Injective a) (hp : ∀ i, a i ≠ -p₀) :
    weights p₀ Δ a * K m l (WithLp.ofLp ∘ (fromChart p₀ ∘ a)) =
      K m l (WithLp.ofLp ∘ a) := by
  let v (i) := a i + p₀
  let w (i) := inversion 0 1 (v i)
  have hv : Function.Injective v := fun _ _ he => ha (add_right_cancel he)
  have hw : Function.Injective w :=
    (Function.LeftInverse.injective (inversion_inversion (0:Space) one_ne_zero)).comp hv
  have hn (i) : v i ≠ 0 := fun he => hp i (eq_neg_of_add_eq_zero_left he)
  have hf := (h _ l _ ((WithLp.ofLp_injective 2).comp hw)).1 _ (p₀).ofLp 1
    (Mesh.Chain.cube_ortho (Equiv.refl _) ![true,true,false]) one_pos
  simp only [Function.comp_apply,mirror,one_smul,Real.one_rpow,one_mul] at hf
  have hi := (h _ l _ ((WithLp.ofLp_injective 2).comp hv)).2
    (fun i he => hn i (congrArg point he))
  simp only [Function.comp_apply,radius_ofLp] at hi
  have hi' : K m l (WithLp.ofLp ∘ w) =
      (∏ i, ‖v i‖ ^ (2*Δ)) * K m l (WithLp.ofLp ∘ v) := by
    refine Eq.trans (congrArg (K m l) ?_) hi
    funext i
    simp [w, inversion_def,one_div]
  have he : K m l (WithLp.ofLp ∘ v) = K m l (WithLp.ofLp ∘ a) := by
    simpa only [v, add_comm p₀, one_smul,Real.one_rpow,one_mul] using
      similarity h l ha p₀ one_pos
  have hc : weights p₀ Δ a * ∏ i, ‖v i‖ ^ (2*Δ) = 1 := by
    rw [weights, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    change ‖v i‖ ^ (-2*Δ) * ‖v i‖ ^ (2*Δ) = 1
    rw [← Real.rpow_add (norm_pos_iff.mpr (hn i)),neg_mul,neg_add_cancel,Real.rpow_zero]
  have ht : K m l (WithLp.ofLp ∘ (fromChart p₀ ∘ a)) = K m l (WithLp.ofLp ∘ w) := by
    refine Eq.trans (congrArg (K m l) ?_) hf
    funext i
    change (p₀).ofLp - (Tier.turn p₀ (w i)).ofLp = _
    rw [sub_eq_add_neg,add_comm]
  rw [ht,hi',he,← mul_assoc,hc,one_mul]

theorem scaled (h : Critical.Interaction.Conformal K Δ) (l : Fin m → Fin 2)
    (ha : Motion.Admissible p₀ a) (w : Space) {s : ℝ} (hs : 0 < s)
    (hp : ∀ i, w + s • a i ≠ -p₀) (c : ℝ) :
    (s^Δ)^m * weights p₀ Δ (fun i => w + s • a i) *
        Free.product c K l (fromChart p₀ ∘ (fun i => w + s • a i)) =
      weights p₀ Δ a * Free.product c K l (fromChart p₀ ∘ a) := by
  have hg : Function.Injective (fun i => w + s • a i) :=
    fun _ _ he => ha.injective (smul_right_injective Space hs.ne' (add_left_cancel he))
  have he : (s^Δ)^m * s ^ (-(m:ℝ)*Δ) = 1 := by
    rw [← Real.rpow_mul_natCast hs.le,← Real.rpow_add hs,neg_mul,mul_comm Δ,
      add_neg_cancel,Real.rpow_zero]
  unfold Free.product
  rw [mul_assoc, mul_left_comm (weights _ _ _) c, mul_left_comm (weights _ _ a) c,
    chart h l hg hp, chart h l ha.injective ha.pole, similarity h l ha.injective w hs,
    mul_left_comm _ c, ← mul_assoc ((s^Δ)^m), he,one_mul]

end Cluster

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading
end
