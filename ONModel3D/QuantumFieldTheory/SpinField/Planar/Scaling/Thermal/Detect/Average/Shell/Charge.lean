module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Local
import Mathlib.Tactic.Linarith

/-! The price of revealing a wall after arbitrary local observations,
in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian
open LayerBridge.Surface (InRegion)
open Stress.Fixed.Construction.Displacement.Report

variable {ν : Channel.State} {X : ℝ} {U Q W : Finset Site} {i : Site} {s : ℝ}
    {D : Finset Label}

theorem addition (hν : LayerBridge.Surface.InRegion β U ν) (X : ℝ) (hu : neighborhood {i} ⊆ U)
    (hq : Q ⊆ U) (hi : i ∉ Q) (hd : sites D ⊆ U) (hy : (flat {i} s).read ⊆ D) :
    cmi (H ν X U) (truth Q) D (truth {i}) ≤ point ν X U i s := by
  let L := Shell.restrict {i} D
  let R := D \ L
  have hl : sites L ⊆ {i} := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hj).2
  have hr : sites R ⊆ U \ {i} := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    obtain ⟨ha, hb⟩ := mem_sdiff.mp hj
    exact mem_sdiff.mpr ⟨hd (mem_image_of_mem _ ha), fun h => hb (mem_filter.mpr ⟨ha,h⟩)⟩
  have he : D = (flat {i} s).read ∪ R ∪ L := by
    rw [union_assoc, show R ∪ L = D from sdiff_union_of_subset (filter_subset _ _),
      union_eq_right.mpr hy]
  have hw := (hν U (Subset.refl _)).window
  have hqi : Disjoint Q {i} := by simpa using hi
  have hq' : sites (truth Q) ⊆ U \ {i} := by
    rw [sites_truth]
    exact fun _ h => mem_sdiff.mpr ⟨hq h, disjoint_left.mp hqi h⟩

  have hn : neighborhood {i} ⊆ boundary i ∪ {i} := by
    rw [boundary, union_comm, union_sdiff_of_subset (subset_neighborhood _)]
  have hI := (subset_neighborhood _).trans hu
  have hN : boundary i ⊆ U := sdiff_subset.trans hu
  have hY : sites (flat {i} s).read ⊆ U := by rw [sites_read]; exact hI
  rw [he]
  apply (through hw X hqi hl (sites_truth _).subset).trans
  rw [cmi_symm]
  apply (through hw X disjoint_sdiff hr hq').trans
  have hb : Disjoint {i} (boundary i) := disjoint_sdiff
  apply (reveal (submodular hw X) (truth_disjoint hb) (truth (U \ {i}))
    (flat {i} s).read).trans
  apply add_le_of_nonpos_right
  rw [union_comm (flat {i} s).read]
  exact frozen hν X hI hN (Subset.refl _) sdiff_subset disjoint_sdiff hn hY

theorem charge (hν : LayerBridge.Surface.InRegion β U ν) (X : ℝ) (hq : Q ⊆ U) (hw : Disjoint W Q)
    (hd : sites D ⊆ U) (hy : (flat W s).read ⊆ D)
    (hn : neighborhood W ⊆ U) {A : Finset Site} (ha : A ⊆ W) :
    cmi (H ν X U) (truth Q) D (truth A) ≤ ∑ i ∈ A, point ν X U i s := by
  induction A using Finset.induction_on with
  | empty =>
    simp only [truth, image_empty, cmi, union_empty, sum_empty]
    linarith
  | @insert x A hx ih =>
    have h : {x} ⊆ W := singleton_subset_iff.mpr (ha (mem_insert_self _ _))
    have hi := disjoint_left.mp hw (ha (mem_insert_self _ _))
    have hu := (subset_insert _ _).trans ha
    have hp : sites (D ∪ truth A) ⊆ U := by
      rw [sites_union, sites_truth]
      exact union_subset hd (hu.trans ((subset_neighborhood _).trans hn))
    have he : (flat {x} s).read ⊆ D ∪ truth A :=
      (image_mono (fun i => (Sum.inr (i, s ^ 2) : Label)) h).trans (hy.trans subset_union_left)
    rw [show insert x A = A ∪ {x} by simp, truth_union, cmi_chain,
      union_singleton, sum_insert hx, add_comm (point ν X U x s)]
    exact add_le_add (ih hu) (addition hν X ((Layer.Ramp.neighbors h).trans hn) hq hi hp he)

variable {c : Site} {r : ℕ} {J : Finset Site}

theorem wall (g : Gap c r J) (hν : LayerBridge.Surface.InRegion β U ν) (X : ℝ)
    (hu : neighborhood (ball c r 2) ⊆ U)
    (hq : g.Q ⊆ U) (hd : sites D ⊆ U) (h : 1 ≤ g.width * r) (s : ℝ) :
    cmi (H ν X U) (truth g.P) (D ∪ (g.screen s).read) (truth g.Q) ≤
      ∑ i ∈ g.face, point ν X U i s := by
  let n := ⌊g.b * r⌋₊ - 1
  let V := move c (box n)
  have hn : n + 1 = ⌊g.b * r⌋₊ := by have := g.radii h; dsimp [n]; omega
  have hv : V ⊆ ball c r g.b :=
    map_subset_map.mpr ((monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ) (by omega))
  have hx : g.P ⊆ V := g.inside.trans <|
    map_subset_map.mpr ((monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ)
      (by have := g.radii h; omega))
  have hf : V ∪ g.face = ball c r g.b := by
    change V ∪ (move c (box ⌊g.b * r⌋₊ \ box n)) = _
    unfold move
    rw [Finset.map_sdiff]
    exact union_sdiff_of_subset hv
  have hz : neighborhood V ⊆ g.face ∪ V := by
    rw [union_comm, hf]
    have he := neighbor_ball c n
    rw [hn] at he
    exact he
  have hB : ball c r g.b ⊆ U := (ball_mono g.two).trans ((subset_neighborhood _).trans hu)
  have hF : g.face ⊆ ball c r g.b := (g.face_subset h).trans sdiff_subset
  have hN := (Layer.Ramp.neighbors (hF.trans (ball_mono g.two))).trans hu

  have hW : sites (D ∪ (g.screen s).read) ⊆ U := by
    rw [sites_union, sites_read]
    exact union_subset hd (hF.trans hB)
  have he := g.outside.mono_right hF
  have hw := (hν U (Subset.refl _)).window
  rw [cmi_symm]
  apply (reveal (submodular hw X) (truth_disjoint he) (truth g.P) _).trans
  apply le_trans (add_le_of_nonpos_right ?_)
  · exact charge hν X hq he.symm hW subset_union_right hN (Subset.refl _)
  rw [cmi_symm, union_comm (D ∪ (g.screen s).read)]
  exact frozen hν X (hv.trans hB) (hF.trans hB) hx hq (g.outside.mono_right hv).symm hz hW

theorem terminal (g : Gap c r J) (hν : LayerBridge.Surface.InRegion β U ν)
    (hu : neighborhood (ball c r 2) ⊆ U)
    (hq : g.Q ⊆ U) (hd : sites D ⊆ U)
    {d : Rate} {N : ℝ} (hc : 72 * |β| ≤ d.C) (hx : 0 < X)
    {μ : Channel.State} {B : ℕ} (hb : 0 < B) (hbr : B ≤ r)
    (hm : X ≤ susceptibility μ B) (h : Ready d r g.width N) (hl : (r : ℝ) ≤ N ^ (4 * d.p)) :
    cmi (H ν X U) (truth g.P) (D ∪ (g.screen (N ^ (16 * d.p))).read) (truth g.Q) ≤
      d.limit N := by
  have hn : 1 ≤ N := by linarith [h.two]
  have hd' : 0 < d.C := by linarith [d.constant]
  have hp : 0 < N := by linarith
  have hr := (one_le_pow₀ hn).trans h.radius
  have hw := h.thick g.width_pos
  have hf := (g.face_count hr).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2) (by norm_num))
  have hB : 1 ≤ B := hb
  have hY : Real.sqrt X ≤ 6 * N ^ (6 * d.p) := (Real.sqrt_le_sqrt hm).trans
    (mass μ (by exact_mod_cast hB) hn ((Nat.cast_le.mpr hbr).trans hl))
  apply (wall g hν X hu hq hd hw _).trans

  calc
    _ ≤ ∑ _ ∈ g.face, d.C * Real.sqrt X / N ^ (16 * d.p) := by
      apply sum_le_sum
      intro i hi
      have hi' : {i} ⊆ ball c r 2 := (singleton_subset_iff.mpr hi).trans
        ((g.face_subset hw).trans (sdiff_subset.trans (ball_mono g.two)))
      exact point_bound hν hx ((Layer.Ramp.neighbors hi').trans hu) (by positivity) hc
    _ = (g.face.card : ℝ) * (d.C * Real.sqrt X / N ^ (16 * d.p)) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul hf (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hY hd'.le) (by positivity))
      (by positivity) (by positivity)).trans h.last

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell
end
