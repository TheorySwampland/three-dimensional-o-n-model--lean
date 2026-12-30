module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Word

/-! To evaluate an insertion word it suffices to represent each
width by an analytic germ at the chosen cutoff. The Euler law is
needed only for the scalar coordinates that separate the tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Direction

open Measured MvPowerSeries
open UniqueCFT.Rigidity.Arc (RealJet QuotientRing)
open Separated (along speed)
open scoped Matrix

variable {ι X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]
    {F : ι → MvPowerSeries ι ℝ} {M n : ℕ} {hz : ∀ i, constantCoeff (F i) = 0}
    {d : Direction ι X}
    [DecidableEq ι] {Ω : Type}

open Germ (formal specialize)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue_read)
open Filter
open scoped Topology

structure Representative (d : Direction ι X) where
  table : ℕ → (ι → ℝ) → X
  center : ∀ k, table k 0 = d.point k
  analytic : ∀ k, AnalyticAt ℝ (table k) 0
  restrict : ∀ k, d.relax k ∘ table (k+1) =ᶠ[𝓝 0] table k

namespace Representative

variable (z : Representative d)

def value (F : ι → MvPowerSeries ι ℝ) (M k : ℕ) (f : X → ℝ) : Separated.Quotient F M :=
  Separated.project F M (QuotientRing.read F M (formal (f ∘ z.table k)))

def velocity (k : ℕ) (i : ι) := d.column k i ∘ z.table (k+1)

omit [DecidableEq ι] in
theorem velocity_analytic (k : ℕ) (i : ι) : AnalyticAt ℝ (z.velocity k i) 0 :=
  (d.analytic k i).comp_of_eq (z.analytic _) (z.center _)

def Motion (C : Ω → X →L[ℝ] ℝ) (F : ι → MvPowerSeries ι ℝ) (M : ℕ) : Prop :=
  ∀ k n (_ : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) c,
    euler n (specialize ψ (formal (C c ∘ z.table k))) =
      ∑ i, specialize ψ (formal (C c ∘ z.velocity k i)) * speed ψ i

theorem residue (hz : ∀ i, constantCoeff (F i) = 0) (k : ℕ) (f : X → ℝ) :
    Separated.residue hz (z.value F M k f) = f (d.point k) := by
  rw [value,Separated.residue_project,residue_read,Germ.constant,Function.comp_apply,z.center]

theorem along_value (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n)
    (k : ℕ) (f : X → ℝ) :
    along hn ψ (z.value F M k f) = specialize ψ (formal (f ∘ z.table k)) := rfl

theorem along_step (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n)
    (k : ℕ) (i : ι) (f : X → ℝ) :
    along hn ψ (z.value F M (k+1) (d.step k i f)) =
      specialize ψ (formal (fun x => fderiv ℝ f (z.table k x) (z.velocity k i x))) := by
  rw [along_value]
  apply congrArg (specialize ψ)
  apply Germ.congr
  filter_upwards [z.restrict k] with x hx
  change d.relax k (z.table (k+1) x) = z.table k x at hx
  rw [Function.comp_apply,step,hx]
  rfl

variable [CompleteSpace X] {C : Ω → X →L[ℝ] ℝ}

def evaluation (hz : ∀ i, constantCoeff (F i) = 0)
    (hC : ∀ x, (∀ c, C c x = 0) → x = 0) (h : z.Motion C F M) :
    Evaluation d F M hz where
  value := z.value F M
  initial k f _ := z.residue hz k f
  chain := by
    intro k f hf n hn ψ
    rw [z.along_value]
    simp_rw [z.along_step]
    refine Germ.chain_of_entries hC (z.analytic k) (z.velocity_analytic k) ?_
      hz hn ψ (h k n hn ψ)
    rw [z.center]
    exact hf

end Representative
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Direction
end
