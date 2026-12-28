module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Span

/-!
# Common extraction before taking the span

The same subsequence gives all separated words and the bilinear
positive-axis limit of all real combinations. Only the original
generators and their reflected copies enter the countable extraction.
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

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Tower

open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open Shell (mirror mirror_nonneg)

variable {E : Type} [AddCommGroup E] [Module ℝ E] {U V : PointSource n}
    {X Y Z' : Observable} {s t : ℕ} {b : ℝ}

variable {ι : Type} {Y : ι → PointSource n}

def both (Y : ι → PointSource n) (i : Bool × ι) : PointSource n :=
  if i.1 then reflected (Y i.2) else Y i.2

theorem Family.extract [Countable ι] (h : Family ν z Y)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ)
        (P : System ν z (n ∘ φ) (span fun i => (Y i).along hφ.tendsto_atTop))
        (H : PointSource.Collection (Bool × ι)),
      PointSource.Joint ν (fun i => (both Y i).along hφ.tendsto_atTop) H ∧
      ∀ x, (P.source x).X = x.val := by
  choose p hp using h.degree
  have hd (i : Bool × ι) : (both Y i).Degree (p i.2) := by
    unfold both
    split
    · exact reflected_degree (hp _)
    · exact hp _
  obtain ⟨φ, hφ, H, hh⟩ := PointSource.exists_joint hν ht hn hd
  have hr (i j : ι) : Regular ν (n ∘ φ) ((Y i).along hφ.tendsto_atTop).X
      ((Y j).along hφ.tendsto_atTop).X :=
    regular_joint hh (hn.comp hφ.tendsto_atTop) (false,i) (true,j) rfl rfl
  obtain ⟨P, hP⟩ := (h.along hφ.tendsto_atTop).exists_system hν hr
  exact ⟨φ, hφ, P, H, hh, hP⟩

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
