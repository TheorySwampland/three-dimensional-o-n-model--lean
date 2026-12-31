module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Slit.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Slit.Vector
import Mathlib.Tactic.FinCases

/-! Put a magnetic packet on the vacuum and read the scalar
across the opposite time plane. The two coordinate conventions
are related by the same signed permutation at every scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Stress.Fixed
open Stiffness.Markov (reindex reindex_symm)
open Equator.Loop.Time.Light.Plane (Whole)
open Selection.Network.Eliminate.Origin.Outside (turn turn_symm_apply V V_ae)
open Axis.Purity.Insert (sandwich box_band)
open Radial.Screen (before one_bounded real_pair carry_eq)
open Planar.Recovery.Plane (face face_le)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (axisSite)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Z : Observable} {p : ℕ}

theorem vacuum_row (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    V ν 0 1 one_bounded = UniqueCFT.Entropy.Planar.vacuum face ν.toMeasure := by
  refine Subtype.ext (Lp.ext ((V_ae ν 0 1 one_bounded).trans ?_))
  rw [show (1 : Observable) ∘ reindex (turn 0) = fun _ => (1:ℝ) from rfl,
    condExp_const face_le]
  exact (UniqueCFT.Entropy.Planar.vacuum_ae _ _).symm

def rotate (p : ℕ) (Z : Observable) : Observable := Z ∘ reindex (turn p).symm

theorem rotate_bounded (p : ℕ) (h : IsBoundedObservable Z) : IsBoundedObservable (rotate p Z) := by
  obtain ⟨hm,C,hC⟩ := h
  exact ⟨hm.comp (reindex (turn p).symm).continuous.measurable, C, fun σ => hC _⟩

theorem rotate_box (h : DependsOn Z (box p : Set Site)) :
    DependsOn (rotate p Z) (box (2*p) : Set Site) := by
  intro σ τ he
  apply h
  intro z hz
  apply he
  have hz' := (PhaseDiagram.Pressure.box_mem_iff _ _).mp hz
  apply (PhaseDiagram.Pressure.box_mem_iff _ _).mpr
  intro j
  rw [turn_symm_apply]
  have h₀ := hz' 0
  have h₁ := hz' 1
  have h₂ := hz' 2
  fin_cases j <;> simp <;> omega

theorem vacuum_pair (hν : IsFreeBoundaryState betaChi ν)
    (hX : IsBoundedObservable X) (hs : DependsOn X (box (2*p) : Set Site))
    (hc : WallFilter.Scalar X) (hZ : IsBoundedObservable Z) (hz : DependsOn Z (box p : Set Site)) :
    (⟪V ν (2*p) X hX, sandwich hν hZ p p (UniqueCFT.Entropy.Planar.vacuum face ν.toMeasure)⟫_ℂ).re =
      Gap.pairing ν (rotate p Z) (shift (axisSite (2*p)) X) := by
  have he : Z = rotate p Z ∘ reindex (turn (0+p)) := by
    funext σ
    rw [zero_add, Function.comp_apply, rotate, Function.comp_apply, reindex_symm]
  have hb := rotate_bounded p hZ
  have hw := before hν one_bounded hb hZ (fun _ _ _ => rfl) he
    (hz.mono fun _ hu => box_band hu) le_rfl le_rfl (by omega : 2*p = 0+p+p)
  have h₀ : shift 0 X = X := by
    funext σ
    exact congrArg X (funext fun z => congrArg σ (zero_add z))
  have hp := mirror_pair hν (w := 0) hb (by rw [h₀]; exact hX) (rotate_box hz)
    (by rw [h₀]; exact hs) hc rfl
  rw [add_zero,h₀] at hp
  rw [← vacuum_row, ← hw, ← real_pair hν, carry_eq, one_mul, real_inner_comm, hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed
end
