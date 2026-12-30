module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Axis.Straight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Reserve
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import Mathlib.Tactic.Linarith

/-! Uniform axial bound, including the straight test. Both the
physical source and the vacuum use the same unit disk for the
exterior preparation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Axis

open Set Metric Biarc
open Strong.Hinge (arc axial axial_radius AxialBound)
open Strong.Opening (union_net open_matrix)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Isolated (planeNet_openLimit)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {d B : ℝ} {Y : Set ℂ}
    [TopologicalSpace.SeparableSpace H]

local notation "M" => planeNet G.net

theorem straight (m : Seamless M) (hc : Corner.Circles G) (hB : 1 ≤ B) (h : Curved G B)
    (f : Frame) (hd : Band 0 d) (ho : IsOpen Y) (hi : Y ⊆ closedBall 0 (d/4))
    (hy : Disjoint (arc (axial f) 0) Y) :
    SlitBound (M (ball 0 1)) G.vacuum (M (arc (axial f) 0 ∩ ball 0 d))
      (join (M (arc (axial f) 0 ∩ ball 0 d)) (M (ball 0 d)).commutant) (M Y) B := by
  have he : IsOpen (Cut.outer 0 d) := isClosed_closedBall.isOpen_compl
  have hk : Disjoint (bend f d 0) Y := by
    rw [bend_zero]
    exact hy.mono_left inter_subset_left
  have ht : Disjoint (Cut.outer 0 d) Y :=
    disjoint_compl_left.mono_right (hi.trans (closedBall_subset_closedBall
      (by linarith only [hd.size])))
  have ha := (m.planar.locality hk).join_left (m.planar.locality ht)
  have hm : Antitone (fun u => M (bend f d u)) :=
    fun _ _ hv => m.planar.isotone (bend_anti f d hv)
  rw [← bend_zero,Price.disk m hc 0 hd.size]
  refine ⟨hB,open_matrix m.planar (planeNet_openLimit G.net) (bend_open f d 0),
    ?_,le_join_left _ _,ha,?_⟩
  · rw [← union_net m (bend_open f d 0) he]
    exact open_matrix m.planar (planeNet_openLimit G.net) ((bend_open f d 0).union he)
  intro Z hZ s hs hz F hf hF
  refine Price.limit (D := fun u => M (bend f d u)) (Q := M (Cut.outer 0 d)) (s := s)
    (Z G.vacuum) hf hm (ha.symm.mono hF le_rfl) (recover m f d _) ?_
  intro δ hδ
  obtain ⟨u,hu,hu'⟩ := exists_between (lt_min hδ (by norm_num : (0:ℝ) < 11))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hu'
  have hn : Band (-u) d := ⟨by rw [abs_neg,abs_of_pos hu]; exact h₂.le,hd.size,hd.small⟩
  have hc' := h f (-u) d hn (neg_ne_zero.mpr hu.ne') Y ho hi
    (hy.mono_left (arc_mono f (neg_nonpos.mpr hu.le)))
  have hh := hc'.bound Z hZ s hs hz F hf hF
  rw [Price.disk m hc 0 hd.size] at hh
  exact ⟨u,⟨hu,h₁⟩,hh⟩

theorem bound (m : Seamless M) (hc : Corner.Circles G) (h : Strong.Edge.Regional G) :
    ∃ B : ℝ, 1 ≤ B ∧ AxialBound G (1/200) B := by
  obtain ⟨B,hB,hb⟩ := curved m hc h
  refine ⟨B,hB,?_⟩
  intro f a l w ha hl Y hy
  obtain ⟨r,hr,he⟩ := axial_radius f ⟨hl.1,hl.2.trans (by norm_num)⟩
  have hd : Band a r := ⟨ha,hl.1.trans_le hr.1,by linarith only [hr.2,hl.2]⟩
  have hi := small hy hl hr.1
  change SlitBound (M (ball 0 1)) G.vacuum (M (arc (axial f) a ∩ (axial f).disk l))
    (join (M (arc (axial f) a ∩ (axial f).disk l)) (M ((axial f).disk l)).commutant)
    (M Y) B
  rw [he]
  by_cases hn : a = 0
  · subst a
    exact straight m hc hB hb f hd hy.opened hi hy.disjoint
  exact hb f a r hd hn Y hy.opened hi hy.disjoint

open Critical Critical.Interaction MeasureTheory NonGaussian
open Loop.Time Rigid.Special.Axis

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2}

theorem actual (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P (fun G _ _ _ => ∃ B, 1 ≤ B ∧ AxialBound G (1/200) B) := by
  intro hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  have hg := Corner.circles hν hS hp hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hr := Cut.regional hν hS hp hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  let q := MagneticNet.Disk.source hν hS ha hl hn hu hW ht (fun n => Real.exp_neg (t n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hn hu hW ht fun n => Real.exp_neg (t n)
  exact bound ⟨q.planar,q.circles⟩ hg hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Axis
