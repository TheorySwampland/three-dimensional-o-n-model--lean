module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Block.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Atom.Refine

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Block

open Filter MeasureTheory Set
open StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Stiffness.Markov (level lower upper mirror reindex)
open Scaling.Equator.Plane (Bit)
open Scaling.Equator.Plane.Bridge
open Scaling.Equator.Loop.Time
open scoped ComplexConjugate ComplexInnerProductSpace

open Time (Bounded readLp readLp_ae project bounded_memLp)
open Light.Plane (Whole)

variable {ν : ProbabilityMeasure Config} {s t : Finset Bit}

open Light.Plane (atom atom_ae)
open Light.Wave (restrictBits)
open Scaling.Equator.Plane (word)
open UniqueCFT.Entropy (readPattern)
open scoped Classical

def seed (x : Row s) : Reading :=
  ⟨(hit x).indicator (fun _ => 1),
    measurable_const.indicator (observed_mono (Stiffness.Markov.level_subset_upper 0 0)
      _ (observed_hit x)),mask_bound ⟨1,fun _ => norm_one.le⟩⟩

theorem compress_seed (ν : ProbabilityMeasure Config) (x : Row s) :
    compress ν (seed x) = atom ν x := by
  have hm : Measurable[face] (seed x).val := measurable_const.indicator (observed_hit x)
  change project (readLp ν (seed x).val hm (bound_read _)) = atom ν x
  apply Subtype.ext
  rw [Time.project_test ν _ hm]
  exact Lp.ext ((readLp_ae ν _ hm (bound_read (seed x))).trans (atom_ae ν x).symm)

theorem seed_refine (hst : s ⊆ t) (x : Row s) :
    seed x = ∑ z : Row t, if restrictBits hst z = x then seed z else 0 := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  funext σ
  rw [Finset.sum_apply,Finset.sum_eq_single (readPattern t (word σ))]
  · have hr : restrictBits hst (readPattern t (word σ)) = readPattern s (word σ) := rfl
    have hz : σ ∈ hit (readPattern t (word σ)) := rfl
    by_cases hσ : σ ∈ hit x
    · have hread : readPattern s (word σ) = x := hσ
      rw [ite_eq_left (hr.trans hread)]
      exact (indicator_of_mem hσ (fun _ => (1:ℂ))).trans (indicator_of_mem hz (fun _ => (1:ℂ))).symm
    · have hread : readPattern s (word σ) ≠ x := hσ
      rw [ite_eq_right (mt (hr.symm.trans ·) hread)]
      exact indicator_of_notMem hσ (fun _ => (1:ℂ))
  · intro z _ hz
    have hσ : σ ∉ hit z := fun h => hz h.symm
    split
    · exact indicator_of_notMem hσ (fun _ => (1:ℂ))
    rfl
  · simp

variable {x y : Row s} (B : Gate x y)

theorem seed_product (hd : Disjoint s t) (a b : Row (s ∪ t)) (σ : Config) :
    star ((seed a).val σ) * (push B (seed b)).val σ =
      if alignedRows x y a b then
        (hit a).indicator (fun ω => (B.factor (reflection 0 0 ω) : ℂ)) σ else 0 := by
  change star ((hit a).indicator (fun _ => (1:ℂ)) σ) *
    ((hit x).indicator (fun ω => (B.factor (reflection 0 0 ω) : ℂ)) σ *
     (hit b).indicator (fun _ => (1:ℂ)) (B.change σ)) = _
  by_cases ha : σ ∈ hit a
  · rw [indicator_of_mem ha,star_one,one_mul]
    by_cases hx : σ ∈ hit x
    · rw [indicator_of_mem hx]
      by_cases hb : B.change σ ∈ hit b
      · rw [indicator_of_mem hb,mul_one,ite_eq_left (B.identifies hd ha hx hb),
          indicator_of_mem ha]
      rw [indicator_of_notMem hb,mul_zero,ite_eq_right (fun h => hb ((B.carries hd h σ).mpr ha))]
    rw [indicator_of_notMem hx,zero_mul,ite_eq_right (fun h : alignedRows x y a b =>
      hx (h.1 ▸ ((hit_union a σ).mp ha).1))]
  rw [indicator_of_notMem ha,star_zero,zero_mul]
  split
  · exact (indicator_of_notMem ha _).symm
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Block
end
