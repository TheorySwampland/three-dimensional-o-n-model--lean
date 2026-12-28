module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Generate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Family

/-! # Joint extraction of a real span with prescribed exterior labels -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι κ E : Type} [AddCommGroup E] [Module ℝ E]
    {Y : ι → PointSource n} {U : κ → PointSource n}

def enlarge (P : System ν z n E) (Y : ι → PointSource n) : E ⊕ ι → PointSource n :=
  Sum.elim P.source Y

theorem enlarge_degree (P : System ν z n E)
    (hd : ∀ a, ∃ p : ℝ, (Y a).Degree p) (a : E ⊕ ι) :
    ∃ p : ℝ, (enlarge P Y a).Degree p := by
  cases a with
  | inl x => exact P.degree x
  | inr a => exact hd a

theorem enlarge_reflect (P : System ν z n E) (S : Symmetry P)
    {θ : ι → ι} (hθ : ∀ a j, (Y (θ a)).X j = flip ((Y a).X j))
    (a : E ⊕ ι) (j : ℕ) :
    (enlarge P Y (Sum.map (S.act (Motion.coord 2)) θ a)).X j =
      flip ((enlarge P Y a).X j) := by
  cases a with
  | inl x =>
    change (P.source (S.act (Motion.coord 2) x)).X j = flip ((P.source x).X j)
    rw [S.value]
    funext σ
    rw [Motion.act_apply,Motion.coord_index]
    rfl
  | inr a => exact hθ a j

/-- Only the original generators, their reflections and the prescribed
exterior labels enter the countable extraction. All real combinations
use the same subsequence. -/
theorem extract_with [Countable κ] [Countable ι] (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop) (hU : Family ν z U)
    (hd : ∀ a, ∃ p : ℝ, (Y a).Degree p) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ)
      (P : System ν z (n ∘ φ) (span fun i => (U i).along hφ.tendsto_atTop))
      (H : PointSource.Collection ((span fun i => (U i).along hφ.tendsto_atTop) ⊕ ι)),
      PointSource.Joint ν (enlarge P (fun a => (Y a).along hφ.tendsto_atTop)) H ∧
      ∀ x, (P.source x).X = x.val := by
  let Z := Sum.elim (both U) Y
  have hZ : ∀ a, ∃ p : ℝ, (Z a).Degree p := by
    rintro (⟨b,i⟩ | a)
    · obtain ⟨p,hp⟩ := hU.degree i
      cases b
      · exact ⟨p,hp⟩
      · exact ⟨p,reflected_degree hp⟩
    exact hd a
  choose d hD using hZ
  obtain ⟨φ,hφ,H,hH⟩ := PointSource.exists_joint hν ht hn hD
  let U' := fun i => (U i).along hφ.tendsto_atTop
  let Y' := fun a => (Y a).along hφ.tendsto_atTop
  let Z' := fun a => (Z a).along hφ.tendsto_atTop
  have hg := hn.comp hφ.tendsto_atTop
  have hr (i j : κ) : Regular ν (n ∘ φ) (U' i).X (U' j).X :=
    regular_joint hH hg (.inl (false,i)) (.inl (true,j)) rfl rfl
  obtain ⟨P,hP⟩ := (hU.along hφ.tendsto_atTop).exists_system hν hr
  have he (a : ι) : ∃ p : ℝ, (Y' a).Degree p :=
    (hd a).imp fun _ hp => hp.along hφ.tendsto_atTop
  have hl : span U' ≤ span Z' :=
    Submodule.span_le.mpr fun _ ⟨i,hi⟩ => Submodule.subset_span ⟨.inl (false,i),hi⟩
  obtain ⟨G,hG⟩ := joint_of_span hH hν ht hg (enlarge_degree P he) (by
    rintro (x | a)
    · change (P.source x).X ∈ span Z'
      rw [hP]
      exact hl x.property
    exact Submodule.subset_span ⟨.inr a,rfl⟩)
  exact ⟨φ,hφ,P,G,hG,hP⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
