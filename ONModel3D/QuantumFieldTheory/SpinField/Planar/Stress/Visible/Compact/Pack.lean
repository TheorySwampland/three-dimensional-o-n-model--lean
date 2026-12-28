module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Magnetic

/-!
# A single distinguished tensor component

Record exactly the component tested by a local sequence. The assigned
magnetic sector is retained. Untested tensor words are set to zero;
the construction makes no assertion of covariance on those labels.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ}

/-- The distinguished component with its center still free to move. -/
def jointTarget (G : ScalarStressKernel 2 (Fin 2)) (c : Part) : PointSource.Family :=
  fun m l => G (m + 1) (Fin.cons (.inr (polarization c)) (.inl ∘ l))

namespace Compact

open scoped Classical

/-- Extend the tested profile to the label type used by magnetic tests. -/
def pack (K : Kernel 2) (c : Part) (H : PointSource.Family) : ScalarStressKernel 2 (Fin 2)
  | 0, l => magneticExtension K 0 l
  | m+1, l => match l 0 with
    | .inl _ => magneticExtension K (m+1) l
    | .inr A =>
      if A = polarization c ∧ ¬ ∃ i T, Fin.tail l i = .inr T then
        H m (Sum.elim id (fun _ => 0) ∘ Fin.tail l)
      else 0

theorem pack_spin (K : Kernel 2) (c : Part) (H : PointSource.Family) (m : ℕ)
    (l : Fin m → Fin 2) : pack K c H m (.inl ∘ l) = K m l := by
  cases m <;> exact magneticExtension_spin K _ l

theorem jointTarget_pack (K : Kernel 2) (c : Part) (H : PointSource.Family) :
    jointTarget (pack K c H) c = H := by
  funext m l
  simp [jointTarget, pack, Function.comp_def]

theorem withCenter_analytic (y : Config 2 m) : AnalyticAt ℝ withCenter y := by
  refine (analyticAt_pi_iff (f := fun i (v : Config 2 m) => withCenter v i)).mpr fun i => ?_
  cases i using Fin.cases with
  | zero => exact analyticAt_const
  | succ j =>
    simp only [withCenter, Fin.cons_succ]
    exact (ContinuousLinearMap.proj j : Config 2 m →L[ℝ] Point 2).analyticAt _

end Compact

/-- The mixed lattice limit with the same ordering of labels as the magnetic tests. -/
abbrev Local.Profile (Z : Local c n) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (G : ScalarStressKernel 2 (Fin 2)) : Prop :=
  Z.source.Profile ν z (jointTarget G c)

theorem Local.Profile.analytic_target (h : Z.Profile ν z G) (l : Fin m → Fin 2)
    {y : Config 2 m} (hy : Function.Injective (withCenter y)) :
    AnalyticAt ℝ (target G c l) y :=
  (h.analytic l hy).comp (Compact.withCenter_analytic y)

theorem Local.Profile.presents (h : Z.Profile ν z G) : Z.Presents ν z G 1 := by
  refine Local.presents_of_continuous
    (fun {_} l {_} hy => (h.analytic_target l hy).continuousAt)
    fun β hβ m l y hy x hx => ?_
  have hh : Tendsto (fun j => position (mesh (n (β j))) ∘ Fin.cons 0 (x j)) atTop
      (𝓝 (withCenter y)) := by
    have h₀ (a : Spacing) : position a 0 = 0 := by funext i; simp [position]
    simp only [Stencil.position_cons, h₀]
    exact (Compact.withCenter_analytic y).continuousAt.tendsto.comp hx
  have hh' := h.converges hβ l [] (fun j => Fin.cons 0 (x j)) _ hy hh
  simp only [Function.comp_apply, differences, List.foldr_nil, PointSource.mixedWord_zero, derivatives] at hh'
  exact hh'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
