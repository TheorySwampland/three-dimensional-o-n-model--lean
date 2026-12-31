module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Joint

/-! Joint Kelvin inversion for an arbitrary compact family
missing the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open scoped RealInnerProductSpace Topology Classical

open MeasureTheory Reference.Observation
open Letter.Packet.Field.Plane (above mirrorField mirrorTest mirror_apply mirror_twice)
open Planar.Recovery.Strong.Magnetic (info evaluate)
open NonGaussian.Pairing (IntegrableWords)
open Critical QFTInfra.Foundation Stress
open Transformation.Similarity (test test_apply test_compact eq_test)
open Planar.Recovery.Smooth.Exterior.Ball (read factor same_record)
variable {Δ : ℝ} {I : Type} [Fintype I] {Q : FieldLaw 2}
open Planar.Recovery.Smooth.Exterior.Ball (values measurable_values)
open UniqueCFT.Kelvin (inv inv_inv inv_eq_zero inv_smooth)
variable {J : Type} {f g h : J → SpinTest 2}

def factorAt (x : Point 2) := (QFTInfra.Foundation.radius x ^ 2)⁻¹

theorem factorAt_pos {x : Point 2} (hx : x ≠ 0) : 0 < factorAt x :=
  inv_pos.mpr (pow_pos (UniqueCFT.radius_pos_of_ne x hx) 2)

theorem factorAt_pow {x : Point 2} (hx : x ≠ 0) (Δ : ℝ) :
    QFTInfra.Foundation.radius (inv x) ^ (2 * Δ - 6) = factorAt x ^ (Δ - 3) := by
  have hp : 0 < QFTInfra.Foundation.radius x := UniqueCFT.radius_pos_of_ne _ hx
  have he : QFTInfra.Foundation.radius (inv x) = (QFTInfra.Foundation.radius x)⁻¹ :=
    UniqueCFT.Kelvin.radius_inv hx
  rw [factorAt,he,← inv_pow,
    ← Real.rpow_natCast_mul (inv_pos.mpr hp).le]
  congr 1
  push_cast
  ring

theorem joint_kelvin (hc : ConformalLaw Q Δ) (hf : ∀ i, HasCompactSupport ⇑(f i))
    (h₀ : ∀ i, 0 ∉ tsupport ⇑(f i)) :
    ∃ g, Joint Q Δ f g {x | x ≠ 0} inv factorAt := by
  have hu (n : ℕ) (d : Fin n → J) := (hc n (f ∘ d) (fun i => hf (d i))).2
    (fun i => h₀ (d i))
  choose G _ hG using fun i => hu 1 (fun _ => i)
  let g (i : J) := G i 0
  have hk (i : J) : IsCompact (inv '' tsupport ⇑(f i)) :=
    (hf i).isCompact.image_of_continuousOn fun x hx =>
      (inv_smooth (fun he => h₀ i (he ▸ hx))).continuousAt.continuousWithinAt
  have hs (i : J) : tsupport ⇑(g i) ⊆ inv '' tsupport ⇑(f i) := by
    refine closure_minimal ?_ (hk i).isClosed
    intro y hy
    have hy' : y ≠ 0 := by
      rintro rfl
      exact hy (hG i 0).1
    refine ⟨inv y,subset_tsupport _ ?_,inv_inv y⟩
    intro hx
    exact hy (((hG i 0).2 y hy').trans (by
      change _ • f i (inv y) = 0
      rw [hx,smul_zero]))
  refine ⟨g,same_record ?_,fun i =>
    (hk i).of_isClosed_subset (isClosed_tsupport _) (hs i),hs,?_⟩
  · intro n d
    obtain ⟨H,hh,hH⟩ := hu n d
    have he : H = g ∘ d := by
      funext i
      apply SchwartzMap.ext
      intro y
      by_cases hy : y = 0
      · subst y
        exact (hH i).1.trans (hG (d i) 0).1.symm
      exact ((hH i).2 y hy).trans ((hG (d i) 0).2 y hy).symm
    exact he ▸ hh
  intro i x hx
  refine ((hG i 0).2 (inv x) (mt inv_eq_zero.mp hx)).trans ?_
  change QFTInfra.Foundation.radius (inv x) ^ (2 * Δ - 6) • f i (inv (inv x)) = _
  rw [inv_inv,factorAt_pow hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
