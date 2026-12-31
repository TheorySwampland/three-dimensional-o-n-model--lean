module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Fold.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Limit.Settle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Step.Span

/-! A uniformly localized correction has a strong limit as soon as the product fixes the separating vector in the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost

open Set Real Metric
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane shadow develop above below)

variable {a c h r u t s w : ℝ} {x y z : ℂ}

open Loop.Time hiding plane
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open Corner.Thin (Advance)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {X : H} {V U : Motion H} {A B : Set ℂ}
    {τ : ℕ → ℝ} {ℱ : Filter Light.Index}

local notation "𝓜" => planeNet G.net

open Filter Fold Limit
open scoped Topology
open UniqueCFT.Modular.Inclusion (Kinematics)
open UniqueCFT.Entropy.Pulse (planeNet_open)
open UniqueCFT.Geometry.Pulse (bounded_develop isOpen_develop)

namespace Stride
theorem conjugation_eq {P : H →L[ℂ] H} {M : VonNeumannAlgebra H}
    (h : op (U⁻¹*V) ∈ M) (hp : P ∈ M.commutant) :
    U.conjStarAlgEquiv P = V.conjStarAlgEquiv P := by
  have hc := VonNeumannAlgebra.mem_commutant_iff.mp hp _ h
  ext x
  obtain ⟨y,rfl⟩ := V.surjective x
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply]
  have he := DFunLike.congr_fun hc y
  change U.symm (V (P y)) = P (U.symm (V y)) at he
  rw [← he,LinearIsometryEquiv.apply_symm_apply]

theorem sep_ball (p : Fold.Separates G X) (r : ℝ) :
    Cyclic (𝓜 (ball 0 r)).commutant X := by
  rw [planeNet_open _ isOpen_ball]
  exact p _ (isOpen_develop isOpen_ball) (bounded_develop isBounded_ball)

theorem into_ball {P : H →L[ℂ] H} (p : Span G U s)
    (hs : |s| ≤ |t|) (h : P ∈ 𝓜 (ball 0 r)) :
    U.conjStarAlgEquiv P ∈ 𝓜 (ball 0 (reach t r)) :=
  p.ball hs r (by rw [mem_conjugate,StarAlgEquiv.symm_apply_apply]; exact h)

theorem inner_limit (K : Kinematics G) (p : Fold.Separates G X) {W : ℕ → Motion H}
    (h : ∀ᶠ n in atTop, op (axis G t * (W n)⁻¹) ∈ 𝓜 (ball 0 r))
    (hf : Tendsto (fun n => W n X) atTop (𝓝 X)) :
    ∃ U, Pointwise W U ∧ Fold.Near G X U (axis G t) := by
  have hl : Settles W X := by
    refine ⟨_,sep_ball p (reach t r),fun A hA => ⟨(axis G t).conjStarAlgEquiv A,?_⟩⟩
    filter_upwards [h] with n hn
    have hs := span_iff.mpr (fun ha hb => axis_carries K (-t) ha hb)
    have hu := into_ball hs (le_of_eq (abs_neg t)) hn
    rw [← axis_inv] at hu
    have he : ((axis G t)⁻¹).conjStarAlgEquiv (op (axis G t * (W n)⁻¹)) =
        op ((W n)⁻¹ * axis G t) := by
      ext x
      change (axis G t).symm (axis G t ((W n).symm (axis G t x))) = _
      rw [LinearIsometryEquiv.symm_apply_apply]
      rfl
    rw [he] at hu
    exact conjugation_eq hu hA
  have hr : Settles (fun n => (W n)⁻¹) X := by
    refine ⟨_,sep_ball p r,fun A hA => ⟨((axis G t)⁻¹).conjStarAlgEquiv A,?_⟩⟩
    filter_upwards [h] with n hn
    exact (conjugation_eq (U := (axis G t)⁻¹) (V := (W n)⁻¹) (by rwa [inv_inv]) hA).symm
  obtain ⟨U,hU,hx⟩ := exists_motion hl hr hf
  refine ⟨U,hU,hx,develop (ball 0 r),isOpen_develop isOpen_ball,
    bounded_develop isBounded_ball,?_⟩
  rw [← planeNet_open _ isOpen_ball]
  exact mem_of_strong h fun x => ((axis G t).continuous.tendsto _).comp (hU.inv x)

end Stride
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end
