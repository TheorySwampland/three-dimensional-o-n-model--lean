module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Contract.Stack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Contract.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active

/-!
# Separation of the active stress and all prefix points
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

open Sphere (Reading planePair planeMirror planeNorm)
open Insertion (pair pair_symm)
open Shell.Visitor (labels points)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ}
    {V : Local c n} {Δ p B ρ ε : ℝ}
    {m : ℕ} {y : Config 2 m} {x : Point 2} {F : Reading}

variable {k d : ℕ} {r t : ℝ} {X : Config 2 k} {w : Fin k → ℝ}

variable {u : Config 2 (k+1)}

theorem Cluster.apart (hX : Cluster (r/4) X)
    (hx : radius x ∈ Set.Icc r (2*r)) (hy : Beyond r y) (hr : 0 < r) :
    Function.Injective (withCenter (Fin.cons x (Fin.append X y))) := by
  have hj : Function.Injective (withCenter (Fin.append X y)) :=
    hX.join ⟨hy.1,fun i => by linarith [hy.2 i]⟩
  refine centered_iff.mpr ⟨Fin.cons_injective_iff.mpr ⟨?_,(centered_iff.mp hj).1⟩,?_⟩
  · rintro ⟨i,hi⟩
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left] at hi
      exact (ne_of_lt (show radius (X i) < radius x by linarith [hX.2 i,hx.1])) (congrArg radius hi)
    | right i =>
      rw [Fin.append_right] at hi
      exact (ne_of_lt (show radius x < radius (y i) by linarith [hy.2 i,hx.2]))
        (congrArg radius hi.symm)
  · intro i
    cases i using Fin.cases with
    | zero =>
      intro h
      have he : x = 0 := h
      have h₀ := hx.1
      simp [he,radius] at h₀
      linarith
    | succ i => exact (centered_iff.mp hj).2 i

theorem Cluster.clear (hX : Cluster (r/4) X)
    (hx : radius x ∈ Set.Icc r (2*r)) (hy : Beyond r y) (ht : t ∈ Set.Ioo 0 (r/100)) :
    Compact.Clear ![x] ![t] (Fin.append X y) := by
  rw [Compact.Clear]
  intro i
  rw [Compact.Clear]
  have hi := hX.join (split_window ht hx hy i).1
  have he : points t (x,Fin.append X y) i ∘ across k m = Fin.append X (points t (x,y) i) :=
    across_apply X _ _ y
  rw [← he] at hi
  have hj := centered_comp hi (across k m).symm.injective
  simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using! hj

theorem Stack.apart (P : Stack k (r/4)) (hr : 0 < r) (hy : Beyond r y)
    (j : P.ι) (hu : u ∈ shell (k+1)) :
    Function.Injective (withCenter
      (Fin.cons (r • u 0) (Fin.append (P.point j (Fin.tail u)) y))) :=
  (P.cluster j (Fin.tail u) (fun i => hu i.succ)).apart (unit_moving hr (hu 0)) hy hr

theorem Stack.clear (P : Stack k (r/4)) (ht : t ∈ Set.Ioo 0 (r/100)) (hy : Beyond r y)
    (j : P.ι) (hu : u ∈ shell (k+1)) :
    Compact.Clear ![r • u 0] ![t] (Fin.append (P.point j (Fin.tail u)) y) :=
  (P.cluster j (Fin.tail u) (fun i => hu i.succ)).clear
    (unit_moving (by linarith [ht.1,ht.2]) (hu 0)) hy ht

theorem smooth_append (P : Stack k r) (j : P.ι) (m : ℕ) :
    ContDiff ℝ ∞ (fun p : Config 2 m × Config 2 k =>
      (Fin.append (P.point j p.2) p.1 : Config 2 (P.length + m))) := by
  refine contDiff_pi.mpr fun i => ?_
  cases i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left]
    exact (contDiff_apply ℝ _ i).comp ((P.smooth j).comp contDiff_snd)
  | right i =>
    simp only [Fin.append_right]
    exact (contDiff_apply ℝ _ i).comp contDiff_fst

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
