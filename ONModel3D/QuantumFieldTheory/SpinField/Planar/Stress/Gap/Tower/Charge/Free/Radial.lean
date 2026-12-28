module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Collision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Separation

/-! # The two-spin expansion at a radial primary insertion -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Tier (Space basis turn basis_unit basis_inner)
open Tier.Ward (Velocity quadratic)
open Gap.Free.Motion (fromChart weights pull original translated response)
open Gap.Free (moved)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {P : System ν z n E}
    {Δ B : ℝ} {m : ℕ} {a : Fin m → Space} {V : Point 2 → Point 2}

local notation "p₀" => basis 2
open WardFlux.Single (localAction)
open Gap.Free.Reading (place labels correl injective_motion)

variable {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}
    {x y : P.carrier} {d : ℝ}

/-- In the chart with a primary at the origin and its reflection at infinity,
the reading along a two-spin ray has a pole of order at most three. -/
theorem radial (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (F : Realization P Δ B) (hx : x ∈ P.quotient.space 3) (hp : F.action.Primary d x)
    (hl : F.action.laplace x = 0) (i : Fin 2) (u : Space) (hu : ‖u‖ = 1) :
    ∃ a b c C : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ),
      |value F (fun _ : Fin 2 => i) x (F.symmetry.J p₀ x) ![t • u,(2:ℝ) • u] -
        (a/t^3 + b/t^2 + c/t)| ≤ C := by
  let l := fun _ : Fin 2 => i
  have ha : Gap.Free.Motion.Admissible p₀ (Ray.initial u) :=
    Ray.admissible hu (by norm_num) (by norm_num) (by norm_num)
  have hb := bounds hν hS h ht F hx (F.symmetry.stable p₀ x hx) l ha (Ray.generic hu)
  have hq := reflected_primary F hp
  obtain ⟨R,hR⟩ := growth F l ha.injective hp hl hq h.lower (by linarith [h.upper])
    (hb.first (basis_unit 2) (Ray.generic hu) 0)
  refine Ray.expand (Δ := Δ) hR hu ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num)] with t ht'
  have hs : t < 2 := by linarith [ht'.2]
  have ht'' := Ray.admissible hu ht'.1 (by linarith [ht'.2]) one_lt_two
  rw [← Ray.scaled u hs]
  exact (scale F l ht'' hp hq (Ray.dilation_pos hs)
    (Ray.scaled_admissible hu ht'.1 ht'.2)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart
end
