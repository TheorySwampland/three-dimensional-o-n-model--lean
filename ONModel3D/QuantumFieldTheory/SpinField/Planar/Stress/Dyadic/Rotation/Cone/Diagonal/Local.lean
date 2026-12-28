module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Polarization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Geometry
public import MaximalCorrelation.Axis

/-! # Finite-support vectors and a fixed delay to the positive half-space -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal

open MeasureTheory Filter
open scoped Topology ComplexConjugate

open NonGaussian
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState)
open Spectrum (HalfWord along)

variable {ν : Grid.Law} {N : Normal} {F G : Observable} {w : Site}


def Local (ν : Grid.Law) (F : Observable) : Prop :=
  ∃ A : Set Site, A.Finite ∧ IsLocalL2 ν.toMeasure A F

def Side (ν : Grid.Law) (N : Normal) (F : Observable) : Prop :=
  ∃ A : Set Site, A.Finite ∧ A ⊆ {x | 0 ≤ N.ht x} ∧ IsLocalL2 ν.toMeasure A F

def move (w : Site) (F : Observable) : Observable := F ∘ QFTInfra.LatticeMaximalCorrelation.translate w

def flip (N : Normal) (F : Observable) : Observable := fun σ => F (σ ∘ N.mirror 0)

def row (ν : Grid.Law) (N : Normal) (F G : Observable) (n : ℕ) :=
  Transfer.reflect N ν.toMeasure (-(n:ℤ)) F G

def trace (ν : Grid.Law) (v w : Site) (F G : Observable) (s t : ℤ) : ℝ :=
  ∫ σ, F σ * move (s • v + t • w) G σ ∂ν.toMeasure

theorem Local.mem (h : Local ν F) : MemLp F 2 ν.toMeasure := by
  obtain ⟨_,_,hf⟩ := h
  exact hf.memLp

theorem Side.toLocal (h : Side ν N F) : Local ν F := by
  obtain ⟨A,ha,_,hf⟩ := h
  exact ⟨A,ha,hf⟩

theorem Local.move (h : Local ν F) (hν : IsFreeBoundaryState betaChi ν) (w : Site) :
    Local ν (move w F) := by
  obtain ⟨A,ha,hf⟩ := h
  exact ⟨_,ha.image (w + ·),hf.pullback (θ := (w + ·)) ((Threshold.reflected hν).1.stationary w)⟩

theorem Local.flip (h : Local ν F) (hν : IsFreeBoundaryState betaChi ν) (N : Normal) :
    Local ν (flip N F) := by
  obtain ⟨A,ha,hf⟩ := h
  exact ⟨_,ha.image _,hf.pullback (N.mirror_preserving (Threshold.reflected hν).1 0)⟩

theorem Side.move (h : Side ν N F) (hν : IsFreeBoundaryState betaChi ν)
    (hw : N.ht w = 0) : Side ν N (move w F) := by
  obtain ⟨A,ha,hs,hf⟩ := h
  refine ⟨_,ha.image (w + ·),?_,hf.pullback (θ := (w + ·))
    ((Threshold.reflected hν).1.stationary w)⟩
  rintro _ ⟨x,hx,rfl⟩
  change 0 ≤ N.ht (w+x)
  rw [map_add,hw,zero_add]
  exact hs hx

theorem Side.add (h : Side ν N F) (g : Side ν N G) : Side ν N (F+G) := by
  obtain ⟨A,ha,hs,hf⟩ := h
  obtain ⟨B,hb,ht,hg⟩ := g
  exact ⟨_,ha.union hb, Set.union_subset hs ht, (hf.mono Set.subset_union_left).add
    (hg.mono Set.subset_union_right)⟩

theorem Side.sub (h : Side ν N F) (g : Side ν N G) : Side ν N (F-G) := by
  obtain ⟨A,ha,hs,hf⟩ := h
  obtain ⟨B,hb,ht,hg⟩ := g
  exact ⟨_,ha.union hb, Set.union_subset hs ht, (hf.mono Set.subset_union_left).sub
    (hg.mono Set.subset_union_right)⟩

theorem Side.smul (h : Side ν N F) (c : ℝ) : Side ν N (c • F) := by
  obtain ⟨A,ha,hs,hf⟩ := h
  exact ⟨_,ha,hs,hf.smul c⟩

theorem Side.sum {ι : Type*} (S : Finset ι) {f : ι → Observable}
    (h : ∀ i, Side ν N (f i)) : Side ν N (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨∅, Set.finite_empty, Set.empty_subset _, IsLocalL2.const _ _ 0⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).add ih

theorem move_move (u v : Site) (F : Observable) :
    move u (move v F) = move (u+v) F := by
  funext σ
  apply congrArg F
  funext x
  exact congrArg σ (add_assoc u v x).symm

theorem move_zero (F : Observable) : move 0 F = F := by
  funext σ
  apply congrArg F
  funext x
  exact congrArg σ (zero_add x)

theorem trace_swap (hν : IsFreeBoundaryState betaChi ν) (v w : Site)
    (F G : Observable) (s t : ℤ) : trace ν v w F G (-s) t = trace ν v (-w) G F s t := by
  let u := s • v + t • (-w)
  have he := (Posterior.shift_preserving hν u).integral_comp'
    (fun σ => F σ * move ((-s) • v + t • w) G σ)
  rw [trace, ← he]
  change (∫ σ, move u F σ * move u (move ((-s) • v + t • w) G) σ ∂ν.toMeasure) = _
  rw [move_move, show u + ((-s) • v + t • w) = 0 by
    unfold u; rw [smul_neg, neg_smul]; abel, move_zero]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal
end
