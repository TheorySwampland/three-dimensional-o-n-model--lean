module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Residue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Outer

/-! # Angular independence of the limiting magnetic vector -/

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

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : Gap.Free.Multipole.Jet.Section P.carrier H}
    {i : Fin 2} {u v : Space} {w : Point 2} {a b : H}

open Gap.Free.Physical (Realized norm_point inversion_outer)
open Gap.Free.Multipole.Jet (Good)
open Insertion.Radial (inv_twice inv_ne inv_continuousAt)

theorem orthogonal (φ : Gap.Free.Multipole.Jet.Section P.carrier H) (x : P.carrier)
    (ha : ∀ w, Good w → ⟪a,φ.val x w⟫_ℝ = 0)
    (hu : ‖u‖ = 1)
    (hb : Tendsto (fun t : ℝ => t • φ.val x (t • u).ofLp) (𝓝[>] 0) (𝓝 b)) :
    ⟪a,b⟫_ℝ = 0 := by
  have ht := (tendsto_const_nhds (x := a)).inner (𝕜 := ℝ) hb
  refine tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds ?_
  filter_upwards [ray_good hu] with t ht
  rw [real_inner_smul_right,ha _ ht,mul_zero]

theorem direction_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (F : Realization P Δ B) (hx : x ∈ P.quotient.space 3) (hp : F.action.Primary d x)
    (hl : F.action.laplace x = 0) (i : Fin 2) (hφ : Realized F i φ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ha : Tendsto (fun t : ℝ => t • φ.val x (t • u).ofLp) (𝓝[>] 0) (𝓝 a))
    (hb : Tendsto (fun t : ℝ => t • φ.val x (t • v).ofLp) (𝓝[>] 0) (𝓝 b)) :
    a = b := by
  have he (w : Point 2) (hw : Good w) : ⟪a-b,φ.val x w⟫_ℝ = 0 := by
    have h₀ : 1 < ‖Gap.Free.point (inversion w)‖ := by rw [norm_point]; exact inversion_outer hw
    obtain ⟨R,g,hR,hg,he⟩ := expansion_outer hν hS h ht F hx hp hl i _ h₀
    obtain ⟨c,hc⟩ := residue hR hg he
    have heq := (hc u hu _ (paired_limit F x hφ hw hu ha)).trans
      (hc v hv _ (paired_limit F x hφ hw hv hb)).symm
    rw [inner_sub_left,sub_eq_zero]
    exact (div_left_inj₀ (Real.rpow_pos_of_pos (Geometry.radius_pos hw.1) (-2*Δ)).ne').mp heq
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_right,orthogonal φ x he hu ha,orthogonal φ x he hv hb,sub_zero]

theorem common (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (F : Realization P Δ B) (hx : x ∈ P.quotient.space 3) (hp : F.action.Primary d x)
    (hl : F.action.laplace x = 0) (i : Fin 2) (hφ : Realized F i φ)
    (hlm : ∀ u : Space, ‖u‖ = 1 → ∃ a,
      Tendsto (fun t : ℝ => t • φ.val x (t • u).ofLp) (𝓝[>] 0) (𝓝 a)) :
    ∃ a, ∀ u : Space, ‖u‖ = 1 →
      Tendsto (fun t : ℝ => t • φ.val x (t • u).ofLp) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨a,ha⟩ := hlm p₀ (basis_unit 2)
  refine ⟨a,fun u hu => ?_⟩
  obtain ⟨b,hb⟩ := hlm u hu
  rwa [direction_eq hν hS h ht F hx hp hl i hφ (basis_unit 2) hu ha hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart
end
