module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Sharp.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Layer
import UniqueCFT.Field.Spectrum.Gram

/-! The horizontal word Gram matrix identifies the physical plane with
the corresponding closed subspace of the half-space realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp

open MeasureTheory StatisticalMechanics
open Recovery.Plane
open Stress.Fixed.Construction.Mesh.Rotation
open Light.Plane (Whole forward)
open UniqueCFT.GNS.Spectrum.Wick (SameGram Total)
open NonGaussian (betaChi)

private theorem eq_of_total {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {m : ι → E} (h : Total m)
    (F G : E →L[ℂ] ℂ) (hEq : ∀ i, F (m i) = G (m i)) (x : E) :
    F x = G x :=
  h.induction (P := fun x => F x = G x) (isClosed_eq F.continuous G.continuous) hEq
    (by rw [map_zero, map_zero])
    (fun _ _ hx hy => by rw [map_add, map_add, hx, hy])
    (fun _ _ hx => by rw [map_smul, map_smul, hx]) x

private theorem reverse_inner_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {x y : E} {a b : F} (h : inner ℂ x y = inner ℂ a b) : inner ℂ y x = inner ℂ b a :=
  (inner_conj_symm (𝕜 := ℂ) y x).symm.trans
    ((congrArg (starRingEnd ℂ) h).trans (inner_conj_symm (𝕜 := ℂ) b a))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem embedding (hν : IsFreeBoundaryState betaChi ν)
    (hd : Dense (Submodule.span ℂ (Set.range (mono ν)) : Set (Whole ν)))
    (L : Spectrum.Layer ν 0 H) :
    ∃ J : Whole ν →ₗᵢ[ℂ] H, ∀ (v : Site), 0 ≤ v 0 → ∀ x y : Whole ν,
      inner ℂ (J x) (L.step v (J y)) = inner ℂ x
        ((forward hν ^ (v 0).toNat) (Cone.spatial hν (Spectrum.across 0 v) (by simp) y)) := by
  have hg : SameGram (mono ν) (fun w => L.V (flat w)) := by
    intro w z
    exact (L.pair (flat w) (flat z)).trans (mono_pair hν w z).symm
  let J := hg.isometry hd
  have hJ (w : Letters) : J (mono ν w) = L.V (flat w) := hg.isometry_apply hd w
  refine ⟨J, fun v hv x y => ?_⟩
  let A := forward hν ^ (v 0).toNat * Cone.spatial hν (Spectrum.across 0 v) (by simp)
  let B := L.step v
  have hbase (w z : Letters) :
      inner ℂ (J (mono ν w)) (B (J (mono ν z))) = inner ℂ (mono ν w) (A (mono ν z)) := by
    change inner ℂ (J (mono ν w)) (L.step v (J (mono ν z))) = inner ℂ (mono ν w) (A (mono ν z))
    rw [hJ w, hJ z, L.step_apply v hv, L.pair]
    exact (shift_pair hν v hv w z).symm
  have hleft (z : Letters) :
      inner ℂ (J x) (B (J (mono ν z))) = inner ℂ x (A (mono ν z)) := by
    let F := (innerSL ℂ (B (J (mono ν z)))).comp J.toContinuousLinearMap
    let G := innerSL ℂ (A (mono ν z))
    have he (w : Letters) : F (mono ν w) = G (mono ν w) := by
      change inner ℂ (B (J (mono ν z))) (J (mono ν w)) = inner ℂ (A (mono ν z)) (mono ν w)
      exact reverse_inner_eq (hbase w z)
    have hx : inner ℂ (B (J (mono ν z))) (J x) = inner ℂ (A (mono ν z)) x :=
      eq_of_total hd F G he x
    exact reverse_inner_eq hx
  exact eq_of_total hd
    ((innerSL ℂ (J x)).comp (B.comp J.toContinuousLinearMap)) ((innerSL ℂ x).comp A) hleft y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp
end
