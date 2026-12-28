module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Physical.Geometry

/-! # A moving reflected test of a primary magnetic pole -/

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

theorem ray_good (hu : ‖u‖ = 1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Good (t • u).ofLp := by
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  have he : ‖t • u‖ = t := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,hu,mul_one]
  refine ⟨?_,?_⟩
  · intro hz
    have hh : t • u = (0:Space) := congrArg Gap.Free.point hz
    exact ht.1.ne' (he.symm.trans ((congrArg norm hh).trans norm_zero))
  rw [← norm_point]
  exact he.trans_lt ht.2

def image (w : Point 2) (u : Space) (t : ℝ) :=
  inversion (Gap.Free.point (inversion w) + t • u).ofLp

theorem image_limit (hw : Good w) (u : Space) :
    Tendsto (image w u) (𝓝[>] 0) (𝓝 w) := by
  have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h₁ := (h.smul_const u).const_add (Gap.Free.point (inversion w))
  rw [zero_smul,add_zero] at h₁
  have h₂ := (point.continuous.tendsto _).comp h₁
  have h₃ := (inv_continuousAt (inv_ne hw.1)).tendsto.comp h₂
  rwa [inv_twice w] at h₃

theorem paired_limit (F : Realization P Δ B) (x : P.carrier) (hφ : Realized F i φ)
    (hw : Good w) (hu : ‖u‖ = 1)
    (ha : Tendsto (fun t : ℝ => t • φ.val x (t • u).ofLp) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun t : ℝ => t * value F (fun _ : Fin 2 => i) x (F.symmetry.J p₀ x)
      ![t • u,Gap.Free.point (inversion w) + t • u]) (𝓝[>] 0)
      (𝓝 (⟪a,φ.val x w⟫_ℝ / radius w ^ (-2*Δ))) := by
  have hw' := image_limit hw u
  have hp := Geometry.radius_pos hw.1
  have hh := ha.inner (𝕜 := ℝ) ((φ.property x w |>.1 hw).continuousAt.tendsto.comp hw')
  have hk := (Geometry.continuous_radius.continuousAt.tendsto.comp hw').rpow_const
    (p := -2*Δ) (Or.inl hp.ne')
  refine (hh.div hk (Real.rpow_pos_of_pos hp _).ne').congr' ?_
  filter_upwards [ray_good hu,hw'.eventually hw.near] with t ht hw''
  have he := hφ.gram x x ht hw''
  rw [show inversion (image w u t) = (Gap.Free.point (inversion w) + t • u).ofLp
    from inv_twice _,← Tower.planeMotion_basis] at he
  have hc := (Real.rpow_pos_of_pos (Geometry.radius_pos hw''.1) (-2*Δ)).ne'
  simp only [Pi.div_apply,Function.comp_apply,real_inner_smul_left,he]
  rw [mul_left_comm, mul_div_cancel_left₀ _ hc]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart
end
