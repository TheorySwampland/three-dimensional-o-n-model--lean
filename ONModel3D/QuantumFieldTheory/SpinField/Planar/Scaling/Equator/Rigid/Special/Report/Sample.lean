module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Couple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Root

/-! Each side of a joint recording uses its own posterior, obtained
by projection of the common sample. The two prior means remain
the original, unshifted means. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation Stress
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response.Root (Weight)
open Stress.Shear.Net.Law Stress.Fixed
open Stress.Shear.Net.Law.Limit (Key Data)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → shiftSpin

variable {I : Type} [Fintype I] {ν : Grid.Law} {μ : FieldLaw 2}
    {z : Spacing → Spacing} {T : Bool → Grid.Table I} {U : Bool → Table I} {e : Spacing}
    {u : Response.Test} {v : Bool → Site} {ρ : ProbabilityMeasure (Data (Bool × I))}
    {c B : ℝ}

def marginal (ρ : ProbabilityMeasure (Data (Bool × I))) (b : Bool) :=
  ρ.map (restrict (branch b))

omit [Fintype I] in
theorem preserving (ρ : ProbabilityMeasure (Data (Bool × I))) (b : Bool) :
    MeasurePreserving (restrict (branch b)) ρ.toMeasure (marginal ρ b).toMeasure :=
  ⟨measurable_restrict _,rfl⟩

theorem root_measurable (ρ : ProbabilityMeasure (Data (Bool × I))) (b : Bool)
    (D : Grid.Table I) (M : ℝ) (w : Weight I) :
    Measurable (root ρ (branch b) D M w) := by
  have he : root ρ (branch b) D M w = Limit.root (marginal ρ b) D M w ∘
      restrict (branch b) := funext (root_restrict (preserving ρ b) D M w)
  rw [he]
  exact (Limit.measurable_root _ _ _ _).comp (measurable_restrict _)

def spin (T : Bool → Grid.Table I) (z : Spacing → Spacing) (e : Spacing)
    (u : Response.Test) (v : Bool → Site) (σ : SpinConfiguration 2) :=
  couple (fun b => Limit.spin (T b) z e u (v b) σ)

def ordinary (U : Bool → Table I) (u : Response.Test) (ω : Field 2) :=
  couple (fun b => Limit.field (U b) u ω)

omit [Fintype I] in
theorem spin_restrict (b : Bool) (σ : SpinConfiguration 2) :
    restrict (branch b) (spin T z e u v σ) = Limit.spin (T b) z e u (v b) σ :=
  couple_restrict (fun d => Limit.spin (T d) z e u (v d) σ) (fun _ _ => rfl) b

omit [Fintype I] in
theorem ordinary_restrict (b : Bool) (ω : Field 2) :
    restrict (branch b) (ordinary U u ω) = Limit.field (U b) u ω :=
  couple_restrict (fun d => Limit.field (U d) u ω) (fun _ _ => rfl) b

theorem ordinary_root
    (h : MeasurePreserving (ordinary U u) μ.toMeasure ρ.toMeasure)
    (b : Bool) (M : ℝ) (w : Weight I) (ω : Field 2) :
    root ρ (branch b) (U b).layout M w (ordinary U u ω) = (U b).rootRead μ M w ω := by
  have hh := (preserving ρ b).comp h
  rw [show restrict (branch b) ∘ ordinary U u = Limit.field (U b) u from
    funext (ordinary_restrict b)] at hh
  rw [root_restrict (preserving ρ b),ordinary_restrict,Limit.root_field hh]

omit [Fintype I] in
theorem spin_table
    (h : MeasurePreserving (spin T z e u v) ν.toMeasure ρ.toMeasure) (b : Bool) :
    MeasurePreserving (Limit.spin (T b) z e u (v b)) ν.toMeasure (marginal ρ b).toMeasure := by
  have hh := (preserving ρ b).comp h
  rwa [show restrict (branch b) ∘ spin T z e u v = Limit.spin (T b) z e u (v b) from
    funext (spin_restrict b)] at hh

theorem spin_root (hν : IsFreeBoundaryState betaChi ν)
    (h : MeasurePreserving (spin T z e u v) ν.toMeasure ρ.toMeasure)
    (hc : 0 < c) (hB : 1 ≤ B) (hp : ∀ k, Posterior.Controlled ρ c B (fun x => x k))
    (b : Bool) (M : ℝ) (w : Weight I) (σ : SpinConfiguration 2) :
    root ρ (branch b) (T b) M w (spin T z e u v σ) =
      Response.Root.root ν M w (T b) (shiftSpin (v b) σ) := by
  rw [root_restrict (preserving ρ b),spin_restrict]
  exact Limit.root_spin hν (spin_table h b) hc hB (controlled_restrict (preserving ρ b) hp)
    M w σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report
end
