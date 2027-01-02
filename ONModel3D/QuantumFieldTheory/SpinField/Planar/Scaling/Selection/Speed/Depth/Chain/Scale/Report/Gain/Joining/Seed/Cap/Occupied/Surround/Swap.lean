module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround.Switch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse.Physical

/-! Use the single physical kernel to exchange the exterior and its reflected image without a chart exception. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround

open Network Network.Flow Network.Flow.Mark Spherical
open QFTInfra.Foundation (Point)
open Reverse (Outside product)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {c : Point 2} {r d b : ℝ}
    {n m : ℕ} {x y : Mark.Space ℝ} {u : Fin n → Leg} {w : Network.Flow.Family}

open Reverse (reflected reflected_leg reflected_injective opposite dilation turn turn_eq)
open Atlas (north north_norm)
open Stress.Geometry (radius_pos)
open UniqueCFT.Kelvin (inv)

variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {s : Book κ}
    {η : Wide} {C A Δ : ℝ} (p : Grade.Raw l s η C A Δ)
    (v : Lens.View F c r)

open Mixed.Magnetic (allowed allow_prod allow_mul)
open Reverse (token_allowed)
variable {a : Fin m → Leg}

theorem legal_product (hu : ∀ i, (u i).1 ≠ c) :
    affine ℝ (shift c) (product u) ∈ allowed ℝ (-north) north := by
  rw [product,map_prod]
  refine allow_prod fun i _ => ?_
  rw [affine_token]
  exact token_allowed (Reverse.domain ((shift_center _).trans_ne (sub_ne_zero.mpr (hu i))))

theorem read (hr : 0 < r) (hu : ∀ i, (u i).1 ≠ c) (ha : ∀ i, (a i).1 ≠ c) :
    p.L (invert c hr (product u * product a)) = p.L (product u * product a) := by
  have he := Grade.Raw.law_similar p.exchangeable p.conformal
  have ho : affine ℝ (shift c) (product u * product a) ∈ allowed ℝ (-north) north := by
    rw [map_mul]
    exact allow_mul (legal_product hu) (legal_product ha)
  have hs := Mixed.Magnetic.Raw.agree p.exchangeable p.continuous p.conformal Reverse.south north_norm
  exact (he _ _).trans ((hs.apply ho).trans (he _ _))

theorem reverse (hr : 0 < r) (hu : ∀ i, Outside c r (u i)) (ha : ∀ i, Outside c r (a i)) :
    p.L (product u * product (opposite c r ∘ a)) =
      p.L (product a * product (opposite c r ∘ u)) := by
  have hu' : ∀ i, (u i).1 ≠ c := fun i => (hu i).ne hr
  have ha' : ∀ i, ((opposite c r ∘ a) i).1 ≠ c := fun i => avoid_center hr ((ha i).ne hr)
  have he : opposite c r ∘ (opposite c r ∘ a) = a :=
    funext fun i => involution hr ((ha i).ne hr)
  rw [← read p hr hu' ha',map_mul,invert_product hr hu',invert_product hr ha',he,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround
end
