module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Density.Box
import Mathlib.Data.Fin.Tuple.Basic

/-! Choose finitely many windows in increasing order. Every compact
test in a corresponding physical patch is obtained from a test in its
window, so the continuation applies on independent neighbourhoods. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Chart

open Critical QFTInfra.Foundation Filter MeasureTheory Set
open Tube (narrow)
open scoped Real ContDiff Topology
open Tube (low high)
open Projection (Inside)

variable {n : ℕ} {s : ℝ}

def Separated (B : Fin n → Box) : Prop :=
  ∀ i j, i < j → ∀ x ∈ (B i).set, ∀ y ∈ (B j).set,
    high x < low y ∧ high (flip x) < low (flip y)

theorem exists_separated (n : ℕ) :
    ∃ (B : Fin n → Box) (δ : ℝ), 0 < δ ∧ Separated B ∧
      ∀ i, ∀ x ∈ (B i).set, δ < low x ∧ δ < low (flip x) := by
  induction n with
  | zero => exact ⟨Fin.elim0,1,one_pos,fun i => i.elim0,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨B,δ,hδ,hB,h⟩ := ih
    obtain ⟨A,d,hd,ha⟩ := exists_box hδ
    refine ⟨Fin.cons A B,min d δ,lt_min hd hδ,?_,?_⟩
    · intro i j hij
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hij).elim
      | succ j =>
        cases i using Fin.cases with
        | zero =>
          rw [Fin.cons_zero,Fin.cons_succ]
          exact fun x hx y hy => ⟨(ha x hx).2.2.1.trans (h j y hy).1,
            (ha x hx).2.2.2.trans (h j y hy).2⟩
        | succ i =>
          rw [Fin.cons_succ,Fin.cons_succ]
          exact hB i j (Fin.succ_lt_succ_iff.mp hij)
    · intro i
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        exact fun x hx => ⟨(min_le_left _ _).trans_lt (ha x hx).1,
          (min_le_left _ _).trans_lt (ha x hx).2.1⟩
      | succ i =>
        rw [Fin.cons_succ]
        exact fun x hx => ⟨(min_le_right _ _).trans_lt (h i x hx).1,
          (min_le_right _ _).trans_lt (h i x hx).2⟩

theorem Box.pull (B : Box) {g : RealTest} (hg : Inside (hyper 1 '' B.set) g) :
    ∃ f : RealTest, Inside B.set f ∧ Image false 1 f g := by
  let u := g ∘ hyper 1
  have hi : tsupport u ⊆ B.set := by
    refine closure_minimal (fun x hx => ?_) B.compact.isClosed
    obtain ⟨y,hy,he⟩ := hg.2 (subset_tsupport _ (show g (hyper 1 x) ≠ 0 from hx))
    rwa [← hyper_injective one_ne_zero he]
  have hu : HasCompactSupport u := B.compact.of_isClosed_subset (isClosed_tsupport _) hi
  have hd : ContDiff ℝ ∞ u := g.smooth'.comp (face_smooth false 1)
  refine ⟨hu.toSchwartzMap hd,⟨hu,hi⟩,⟨hg.1,?_⟩,fun _ _ => rfl⟩
  have hc : IsCompact (hyper 1 '' tsupport u) := hu.isCompact.image (face_smooth false 1).continuous
  refine closure_minimal (fun y hy => ?_) hc.isClosed
  obtain ⟨x,-,rfl⟩ := hg.2 (subset_closure hy)
  exact ⟨x,subset_closure (show x ∈ Function.support u from hy),rfl⟩

def Box.patch (s : ℝ) (B : Box) : Set (Point 2) :=
  (fun x => s⁻¹ • x) ⁻¹' (hyper 1 '' B.set)

theorem Box.patch_near (B : Box) (hs : 0 < s) :
    B.patch s ∈ 𝓝 (s • hyper 1 B.point) := by
  have hc : Continuous (fun x : Point 2 => s⁻¹ • x) := by fun_prop
  refine hc.continuousAt.preimage_mem_nhds ?_
  rw [inv_smul_smul₀ hs.ne']
  exact (face_open false one_ne_zero).image_mem_nhds B.near

theorem Separated.charts {B : Fin n → Box} (h : Separated B) (Δ : ℝ) (hs : 0 < s)
    {g : Fin n → RealTest} (hg : ∀ i, Inside ((B i).patch s) (g i)) :
    ∃ f : Fin n → RealTest, Admissible f ∧ ∀ i, Image false 1 (f i) (stretch Δ hs (g i)) := by
  have he (i) : Inside (hyper 1 '' (B i).set) (stretch Δ hs (g i)) := by
    refine stretch_inside Δ hs (fun x hx => ?_) (hg i)
    change s⁻¹ • s • x ∈ hyper 1 '' (B i).set at hx
    rwa [inv_smul_smul₀ hs.ne'] at hx
  choose f hi hf using fun i => (B i).pull (he i)
  refine ⟨f,⟨⟨fun i => (hi i).1,fun i _ hx => (B i).small ((hi i).2 hx),?_⟩,
    fun i _ hx => (B i).real _ ((hi i).2 hx),?_⟩,hf⟩
  · exact fun i j hij x hx y hy => (h i j hij x ((hi i).2 hx) y ((hi j).2 hy)).1
  · exact fun i j hij x hx y hy => (h i j hij x ((hi i).2 hx) y ((hi j).2 hy)).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Chart
