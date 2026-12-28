module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Table

/-! # Signed magnetic circulation in terms of compact sampled packets -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r : ℕ}
    {a : Spacing} {B : ℝ} {U : Discrete.Raw}
    {l : Fin n → Fin 2} {x : Fin n → Site}

open Equator.Trace.Source.Local (Supported samples mask pinned)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (exists_box_of_hasCompactSupport)

variable {D : Finset Site} {f : Fin n → RealTest} {p : RealTest}
    {s : Spacing} {H M q : ℕ} {J : (Fin 2 → Site) → ℕ}

theorem supported (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing)
    (f : Fin n → RealTest) (hc : ∀ i, HasCompactSupport ⇑(f i)) :
    ∃ D : Finset Site, Supported D (samples ν a f) := by
  choose R hR using fun i => exists_box_of_hasCompactSupport a.property (hc i)
  refine ⟨Finset.univ.biUnion (fun i => box (R i)),fun i y hy => ?_⟩
  have he : y ∉ box (R i) := fun h => hy (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)
  rw [samples,sampleCoeff,hR i _ he,mul_zero]

theorem common_support (ν : ProbabilityMeasure (SpinConfiguration 2)) (a s : Spacing)
    (i : Separate.Test) (p : RealTest) :
    ∃ D : Finset Site, Supported D (samples ν a i.f) ∧
      Supported D (samples ν a (fun _ : Fin 2 => Tail.truncate s p)) := by
  obtain ⟨A,hA⟩ := supported ν a i.f i.compact
  obtain ⟨B,hB⟩ := supported ν a (fun _ : Fin 2 => Tail.truncate s p)
    (fun _ => Tail.compact s p)
  exact ⟨A ∪ B,fun j y hy => hA j y (fun h => hy (Finset.mem_union_left _ h)),
    fun j y hy => hB j y (fun h => hy (Finset.mem_union_right _ h))⟩

theorem tested_word (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r B) (hs : Supported D (samples ν a f))
    (H : ℕ) (l : Fin n → Fin 2) (k : Fin n) (i j : Fin 3) (y : Site) :
    tested ν a U l (weight ν a f) (fun _ => H) k i j y =
      Equator.Trace.Source.Local.curl D
        (mask (samples ν a f) k (fun z => potential a H z i j y)) l ν U i j y :=
  Equator.Trace.Source.Local.table hν hU l f hs H k i j y

theorem tested_pair (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r B)
    (hs : Supported D (samples ν a (fun _ : Fin 2 => Tail.truncate s p)))
    (q : ℕ) (J : (Fin 2 → Site) → ℕ)
    (l : Fin 2 → Fin 2) (k : Fin 2) (i j : Fin 3) (y : Site) :
    tested ν a U l (Tail.pairWeight ν a s p q) J k i j y =
      ∑ z ∈ D, Equator.Trace.Source.Local.curl D
        (pinned (samples ν a (fun _ => Tail.truncate s p))
          (fun x => Contact.retained q x * potential a (J x) (x k) i j y) z) l ν U i j y := by
  refine Eq.trans ?_ (Equator.Trace.Source.Local.paired_table hν hU l _ hs q J k i j y)
  exact tsum_congr fun x => by rw [Tail.pairWeight,mul_comm (Contact.retained q x)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward
end
