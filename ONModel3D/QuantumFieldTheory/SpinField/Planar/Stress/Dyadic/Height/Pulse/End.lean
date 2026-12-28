module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Rect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Layout

/-! # True endpoints for the two shell estimates

The inner family tests the center against the distant box. The
outer family starts at the enlarged center and tests against the
ring. Its conditional information is then read in reverse order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal


open Scaling.Equator.Window

namespace Band

variable {c v x : Site} {L : ℕ} {J : Finset Site}

def source (c : Site) (L : ℕ) (v : Site) (e : Bool) : Finset Site :=
  if e then centralBox c L v else tile c L v

def sink (c : Site) (L : ℕ) (v : Site) (e : Bool) : Finset Site :=
  if e then ring c L v else distantBox c L v

def domain (c : Site) (L : ℕ) (v : Site) : Finset Site :=
  move (center c L v) (box (7 * width L))

theorem source_subset (c : Site) (L : ℕ) (v : Site) (e : Bool) :
    source c L v e ⊆ move (center c L v) (box (unit e * width L)) := by
  cases e
  · intro x hx
    change x ∈ tile c L v at hx
    rw [tile,mem_move_box] at hx
    refine (mem_move_box ..).mpr (hx.trans (Nat.cast_le.mpr ?_))
    rw [show unit false = 1 from rfl,one_mul]
    unfold width
    omega
  exact Finset.Subset.refl _

theorem sink_disjoint (c : Site) (v : Site) (hL : 1 ≤ L) (e : Bool) :
    Disjoint (sink c L v e)
      (move (center c L v) (box ⌊(8:ℝ)/5 * (unit e * width L : ℕ)⌋₊)) := by
  cases e
  · simp only [sink,Bool.false_eq_true,ite_false,distantBox,unit,one_mul]
    exact Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  change x ∈ ring c L v at hx
  apply (Finset.mem_sdiff.mp hx).2
  rw [ball,mem_move_box,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [mem_move_box] at hy
  refine (hy.trans (Nat.floor_le (by positivity))).trans ?_
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  norm_num [unit,width]
  linarith

theorem ball_subset_domain {m : ℕ} (hm : m ≤ 4) : ball c L v m ⊆ domain c L v := by
  intro x hx
  rw [ball,mem_move_box] at hx
  rw [domain,mem_move_box]
  refine hx.trans (Nat.cast_le.mpr ?_)
  have hu := Nat.mul_le_mul_right (width L) hm
  unfold width at hu ⊢
  omega

theorem sink_subset (c : Site) (L : ℕ) (v : Site) (e : Bool) :
    sink c L v e ⊆ domain c L v := by
  cases e
  · exact fun _ hx => (Finset.mem_sdiff.mp hx).1
  exact fun _ hx => ball_subset_domain (m := 4) le_rfl (Finset.mem_sdiff.mp hx).1

theorem pins_subset (c : Site) (L : ℕ) (hJ : J ∈ pinsets v) :
    region c L J ⊆ domain c L v := by
  intro x hx
  refine ball_subset_domain (m := 3) (by decide) ?_
  exact mem_ball.mpr ((mem_pinsets.mp hJ).1 (mem_region.mp hx))

theorem law_eq (c : Site) (L : ℕ) (v : Site) :
    law (center c L v) (5 * width L) =
    volumeLaw betaChi (move (center c L v) (box (20 * width L))) 0 (exterior 0) := by
  rw [law,show 4 * (5 * width L) = 20 * width L by omega]

def info (ν : Grid.Law) (c : Site) (L : ℕ) (v : Site) (J : Finset Site)
    (e : Bool) (Y : Ramp.Panel) : ℝ≥0∞ :=
  let X := boxSum ν (width L)
  let μ := law (center c L v) (5 * width L)
  ENNReal.ofReal (UniqueCFT.Entropy.cmi (Ramp.White.H μ X)
    (Ramp.truth (source c L v e)) (Ramp.truth (region c L J) ∪ Y.read)
    (Ramp.truth (sink c L v e)))

section
variable {I : Type} (N : Nets) (ν : Grid.Law) (r : ℕ) (ω : Nets.Sample) (b : Bool)
    (j : I → Nets.Label) (A : Finset I) (c : Site) (L : ℕ) (v : Site)
    (J : Finset Site) (x : Profile)

theorem innerInfo_eq :
    innerInfo N ν r ω b j A c L v J x =
      info ν c L v J false
        (whitePanel N ν r ω b j (innerRows N ω c L v j A) (boxSum ν (width L)) x) := rfl

theorem outerInfo_eq :
    outerInfo N ν r ω b j A c L v J x =
      info ν c L v J true
        (whitePanel N ν r ω b j (outerRows N ω c L v j A) (boxSum ν (width L)) x) := by
  simp only [outerInfo,info]
  rw [UniqueCFT.Entropy.cmi_symm]
  rfl

end

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
