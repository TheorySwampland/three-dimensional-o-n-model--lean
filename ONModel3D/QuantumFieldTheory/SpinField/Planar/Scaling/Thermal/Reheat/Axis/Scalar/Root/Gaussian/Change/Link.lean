module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update.Bill
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Adjacent

/-! The scalar readings of any two adjacent nets, given by the number of
lattice steps in a unit length and by the net spacing in this length. The
difference is the change of cutoff and a sum of displaced local updates.
The dyadic step on one mesh is a special case. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root
open Contact (ScalarTest)

/-- The scalar reading of a net of spacing h with n lattice steps in the
unit length. -/
def scalar (d : Design) (b : Length.Band) (n : ℕ) (h : ℝ) : Part → Observable :=
  (Grid.Net.plan (Grid.Window.standard d.k d.hk) (XY.freeState b) (Grid.heights d.k d.height)
    d.k (n*h) (Mesh.depth d.A h)).scalars (XY.freeState b) (n*h) (Mesh.depth d.A h) ((d.k:ℝ)^3)

theorem raw_eq (d : Design) (b : Length.Band) (a : Spacing) (j : ℕ) :
    d.raw b a j = d.scalar b (level a j) (fraction j) := rfl

/-- One paired grid with the two given nets as its marginals. -/
structure Link (d : Design) (s : ℕ → ℝ) (n m : ℕ) (N : Nets) : Prop where
  count : N.k = d.k
  height : N.D = d.height
  scales : N.Scheduled s d.A n m

/-- The common support of the two readings and of their updates. -/
def breadth (d : Design) (s : ℕ → ℝ) (m : ℕ) := 6 * reportRadius s 204 d.A m

/-- The changes of the two cutoffs to the common one. -/
def turnover (d : Design) (N : Nets) (b : Length.Band) (s : ℕ → ℝ) (n m : ℕ) (c : Part) :=
  N.clipping d.window (XY.freeState b) c true (Mesh.depth d.A (s m)) -
  N.clipping d.window (XY.freeState b) c false (Mesh.depth d.A (s n))

variable {d : Design} {a : Spacing} {j n m : ℕ} {s : ℕ → ℝ} {N : Nets}

theorem scalar_local (d : Design) (b : Length.Band) {n : ℕ} {h : ℝ} (hn : 0 < n) (hh : 0 < h)
    (hh' : h ≤ 1) (c : Part) :
    Continuous (d.scalar b n h c) ∧
      DependsOn (d.scalar b n h c)
        (box (Grid.Net.reach (n*h) (Mesh.depth d.A h)) : Set Site) := by
  let W := Grid.Window.standard d.k d.hk
  let H := Grid.heights d.k d.height
  have hk : 1 ≤ (d.k:ℝ) := by linarith only [d.hk]
  have hM := Mesh.depth_one d.hA hh hh'
  obtain ⟨B,hB,hv⟩ := valid W (XY.freeState b) H (n*h) hk hM
  exact plan_entry hv one_pos hB hM (by positivity : 0 < (d.k:ℝ)^3)
    (mul_pos (Nat.cast_pos.mpr hn) hh) (roots W (XY.freeState b) H (n*h) hk hM) c

theorem Pair.link (h : d.Pair a j N) : d.Link (schedule a) (level a j) (level a (j+1)) N :=
  ⟨h.count,h.height,h.scales⟩

namespace Link

theorem exists_of_large (d : Design) (ha : Adjacent s n m)
    (hn : 4*d.k ≤ Mesh.length s n) (hm : 4*d.k ≤ Mesh.length s m) : ∃ N, d.Link s n m N := by
  obtain ⟨N,h₁,h₂,h₃⟩ := Nets.scheduled_exists d.k d.hk d.height ha d.hA hn hm
  exact ⟨N,h₁,h₂,h₃⟩

variable (h : d.Link s n m N) (b : Length.Band) (c : Part)
include h

theorem breadth_eq : d.breadth s m = 3 * (2 * N.reach) := by
  rw [breadth,h.scales.reach_eq]
  omega

theorem depth_one : 1 ≤ Mesh.depth d.A (s m) := h.scales.one d.hA

theorem length_pos : 0 < Mesh.length s m := h.scales.fine ▸ N.length_pos true

theorem reach_pos : 0 < N.reach := by
  rw [h.scales.reach_eq]
  apply Nat.ceil_pos.mpr
  exact mul_pos (mul_pos (by norm_num) h.length_pos) (zero_lt_one.trans_le h.depth_one)

theorem coarse_eq : d.scalar b n (s n) c =
    N.scalar d.window (XY.freeState b) c false (Mesh.depth d.A (s n)) := by
  rw [Nets.scalar,h.count,h.height,h.scales.coarse]
  rfl

theorem fine_eq : d.scalar b m (s m) c =
    N.scalar d.window (XY.freeState b) c true (Mesh.depth d.A (s m)) := by
  rw [Nets.scalar,h.count,h.height,h.scales.fine]
  rfl

theorem split : d.scalar b m (s m) c - d.scalar b n (s n) c =
    d.turnover N b s n m c + shiftSum (2 * N.reach) (d.increment N b c) := by
  rw [h.fine_eq b c,h.coarse_eq b c,increment,
    ← Gaussian.Update.reroot N d.window b h.scales.comparable c (by omega : N.reach ≤ 2*N.reach)]
  unfold turnover Nets.clipping
  abel

theorem local_increment (u : Site) :
    let V := d.increment N b c u
    Continuous V ∧ DependsOn V (box (2*N.reach) : Set Site) ∧
      (∫ σ, V σ ∂(XY.freeState b).toMeasure) = 0 :=
  Gaussian.Update.difference_local N d.window b h.scales.comparable c le_rfl u

theorem increment_bound {p : ℕ} (hp : 1 ≤ p) :
    Gaussian.Update.ArrayBound b (2*N.reach) (d.increment N b c) p
      (d.arrayCost p * (Mesh.length s m)⁻¹ ^ 3 * Mesh.depth d.A (s m)^27) := by
  refine ⟨fun u _ => ⟨(h.local_increment b c u).1,
    Gaussian.Update.difference_rotate N d.window b c u,(h.local_increment b c u).2.1⟩,
    fun u _ => (h.local_increment b c u).2.2,
    fun u _ => Pair.reflected b c u,?_⟩
  intro μ hμ
  have hi := N.intensity_sum h.scales.coarse h.scales.fine h.scales.adjacent
  have hh := Gaussian.Update.massPrice_pos N d.window p
  have hm := h.depth_one
  refine (Gaussian.Update.difference_moment N d.window b h.scales.comparable hp c
    le_rfl (h.scales.depth_upper d.hA) hμ).trans ?_
  refine (mul_le_mul_of_nonneg_right hi (by positivity :
    0 ≤ Gaussian.Update.massPrice N d.window p * (4*Mesh.depth d.A (s m))^27)).trans_eq ?_
  rw [Gaussian.Update.massPrice,Gaussian.Update.price,h.count,mul_pow (4:ℝ)]
  unfold arrayCost
  ring

theorem sum_cost {μ : Grid.Law} (hμ : Gaussian.Update.Input b (2*N.reach) μ) :
    (∑ u ∈ box (2*N.reach), lpNorm (d.increment N b c u) 4 μ.toMeasure) ≤
      d.arrayCost 4 * (Mesh.length s m)⁻¹ ^ 3 * Mesh.depth d.A (s m)^27 := by
  have hi := N.intensity_sum h.scales.coarse h.scales.fine h.scales.adjacent
  have hh := Gaussian.Update.massPrice_pos N d.window 4
  have hm := h.depth_one
  refine (Gaussian.Update.sum_difference N d.window b h.scales.comparable c
    le_rfl (h.scales.depth_upper d.hA) hμ).trans ?_
  refine (mul_le_mul_of_nonneg_right hi (by positivity :
    0 ≤ Gaussian.Update.massPrice N d.window 4 * (4*Mesh.depth d.A (s m))^27)).trans_eq ?_
  rw [Gaussian.Update.massPrice,Gaussian.Update.price,h.count,mul_pow (4:ℝ)]
  unfold arrayCost
  ring

end Link

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
end
