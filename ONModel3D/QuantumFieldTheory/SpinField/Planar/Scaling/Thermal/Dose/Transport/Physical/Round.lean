module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Board
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Supply.Reset
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge.Disk
import Mathlib.Tactic.Linarith

/-! The disks of the physical plane are recovered from pairs of holes, one of which
covers a smaller disk while the other one is a small square outside. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time
open Equator.Plane.Bridge (Config)
open Light.Plane (nested nested_le origin localNet Hilbert)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Arm.Diagonal (net)
open Planar.Recovery.Plane.Embedding (j)
open Lower.Contact (openSquare squareUnion)
open Lower.Frame (Halo group)
open scoped Topology


private theorem far_square {z c w : ℂ} {d : ℝ} (h₁ : w ∈ openSquare z (2*d)) (h₂ : w ∈ openSquare c (2*d)) :
    ‖z - c‖ < 8 * d := by
  have hr : |(z - c).re| < 4 * d := by
    rw [Complex.sub_re, abs_lt]
    have := abs_lt.mp h₁.1
    have := abs_lt.mp h₂.1
    constructor <;> linarith
  have hi : |(z - c).im| < 4 * d := by
    rw [Complex.sub_im, abs_lt]
    have := abs_lt.mp h₁.2
    have := abs_lt.mp h₂.2
    constructor <;> linarith
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by linarith)

/-- A finite union of squares around a disk, away from a given outer point. -/
private theorem cover_disc {ρ d : ℝ} (hd : 0 < d) (z : ℂ) (hz : ρ + 8 * d ≤ ‖z‖) :
    ∃ S : Finset ℂ, disc ρ ⊆ squareUnion S d ∧ Disjoint (squareUnion S (2*d)) (openSquare z (2*d)) := by
  obtain ⟨S, hS, hc⟩ := (isCompact_closedBall (0:ℂ) ρ).elim_nhds_subcover (fun c => openSquare c d)
    fun c _ => (Lower.Contact.openSquare_open c d).mem_nhds (by simp [openSquare, hd])
  refine ⟨S, Metric.ball_subset_closedBall.trans hc, _root_.Set.disjoint_left.mpr fun w hw hwz => ?_⟩
  obtain ⟨c, hcS, hwc⟩ := _root_.Set.mem_iUnion₂.mp hw
  have h₁ := far_square hwz hwc
  have h₂ : ‖c‖ ≤ ρ := mem_closedBall_zero_iff.mp (hS c hcS)
  have h₃ := norm_le_norm_add_norm_sub' z c
  linarith


variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Planar.Recovery.Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "P" => Light.Plane.realize hν v₀ τ
local notation "N" => localNet hν v₀ τ
local notation "J" => j r hν hS ha hl hn hu v₀ ht he
local notation "D₀" => net P N J

private theorem single (x : ℂ) (d : ℝ) : squareUnion {x} d = openSquare x d := by simp [squareUnion]

include r hS ha hl hn he in
/-- A board with a small square around a point outside a disk. -/
theorem board_at {b : ℝ} (hb : 0 < b) {x : ℂ} (hx : b < ‖x‖) :
    ∃ X Y, Nonempty (Board N D₀ (upper hν hW τ) X Y) ∧ disc b ⊆ X ∧ IsOpen Y ∧ x ∈ Y := by
  let d := (‖x‖ - b) / 8
  have hd : 0 < d := div_pos (sub_pos.mpr hx) (by norm_num)
  obtain ⟨C, hC, hdis⟩ := cover_disc hd x (ρ := b) (by change b + 8 * ((‖x‖ - b) / 8) ≤ ‖x‖; linarith)
  let g : Fin 2 → Halo := ![⟨C, d, hd⟩, ⟨{x}, d, hd⟩]
  obtain ⟨s, hs, hsm⟩ := Lower.Frame.Halo.simultaneous (K := Unit) μ fun _ => g
  have h₀ := (g 0).bounds hs
  have h₁ := (g 1).bounds hs
  have k₀ : disc b ⊆ (g 0).hole s := hC.trans (subset_closure.trans h₀.1)
  have k₁ : x ∈ (g 1).hole s := h₁.1 (subset_closure (by
    change x ∈ squareUnion {x} d
    rw [single]
    simp [openSquare, hd]))
  have hap : Disjoint (closure ((g 0).outer s)) (closure ((g 1).outer s)) := by
    refine hdis.mono h₀.2.2 (h₁.2.2.trans ?_)
    change squareUnion {x} (2*d) ⊆ _
    rw [single]
  have hv : Halo.Valid g μ s := {
    parameter := hs
    smooth := hsm ()
    inhabited := fun i => by
      fin_cases i
      · exact ⟨0, k₀ (Metric.mem_ball_self hb)⟩
      · exact ⟨x, k₁⟩
    apart := fun i k hik => by
      fin_cases i <;> fin_cases k
      · exact absurd rfl hik
      · exact hap
      · exact hap.symm
      · exact absurd rfl hik }
  obtain ⟨X', Y', oX, oY, bX, bY, cX, cY, hd', -, -⟩ := hv.windows {0} (fun _ => _root_.Set.univ)
    fun _ => ⟨isOpen_univ, _root_.Set.subset_univ _⟩
  have hc : ({0} : _root_.Set (Fin 2))ᶜ = {1} := by
    ext i
    fin_cases i <;> simp
  have hh := Lower.Frame.holes_physical r hν hS ha hl hn hW ht he hv (I := {0}) (_root_.Set.singleton_nonempty 0)
    (by rw [hc]; exact _root_.Set.singleton_nonempty 1) oX oY bX bY cX cY hd'
  refine ⟨_, _, exists_board r hν hS ha hl hn hu hW ht he hh, ?_, ?_, ?_⟩
  · rw [Lower.Frame.group_singleton]
    exact k₀
  · rw [hc, Lower.Frame.group_singleton]
    exact (g 1).hole_open s
  · rw [hc, Lower.Frame.group_singleton]
    exact k₁

include r hS ha hl hn he in
/-- The physical plane net is determined by its boards. -/
theorem round : Round N D₀ (upper hν hW τ) := by
  have hg := (Planar.Recovery.Plane.Physical.generation hν hS ha hl hn hu hW ht he).generated
  refine ⟨Planar.Recovery.Plane.Arm.Diagonal.abelian, fun b s hb hs => hg.mono (Metric.ball_subset_ball hs), ?_,
    fun s hs T hT => hg.generate _ T Metric.isOpen_ball fun x hx => ?_, fun b s hb hs Q hQ => ?_⟩
  · obtain ⟨X, Y, hB, -⟩ := board_at r hν hS ha hl hn hu hW ht he one_pos (x := 2) (by norm_num)
    exact ⟨X, Y, hB⟩
  · obtain ⟨b, h₁, h₂⟩ := exists_between (mem_ball_zero_iff.mp hx)
    exact ⟨disc b, Metric.isOpen_ball, mem_ball_zero_iff.mpr h₁, hT b ((norm_nonneg x).trans_lt h₁) h₂⟩
  · obtain ⟨c, h₁, h₂⟩ := exists_between hs
    let T := UniqueCFT.Entropy.Planar.dual {Q}
    have hT : N (Metric.closedBall 0 b)ᶜ ≤ T := by
      refine hg.generate _ T Metric.isClosed_closedBall.isOpen_compl fun x hx => ?_
      obtain ⟨X, Y, hB, hX, hY, hxY⟩ := board_at r hν hS ha hl hn hu hW ht he hb (x := x)
        (not_le.mp fun h => hx (mem_closedBall_zero_iff.mpr h))
      refine ⟨Y, hY, hxY, fun A hA => ?_⟩
      have hq := VonNeumannAlgebra.mem_commutant_iff.mp (hQ X Y hB (hg.mono hX))
      refine UniqueCFT.Entropy.Planar.mem_dual.mpr (_root_.Set.mem_centralizer_iff.mpr ?_)
      rintro m (hm | hm)
      · rw [_root_.Set.mem_singleton_iff.mp hm]
        exact (hq A hA).symm
      · have h := congrArg star (hq (star A) (star_mem hA))
        rw [star_mul, star_mul, star_star] at h
        rw [← _root_.Set.mem_singleton_iff.mp (_root_.Set.mem_star.mp hm), star_star] at h
        exact h
    have ho := Planar.Recovery.Plane.Physical.outer hν hS ha hl hn hu hW ht he
      (A := Metric.closedBall (0 : ℂ) b) (B := Metric.ball 0 s) Metric.isBounded_closedBall Metric.isOpen_ball
      (Metric.nonempty_ball.mpr (hb.trans hs)) (by
        rw [Metric.isClosed_closedBall.closure_eq]
        exact Metric.closedBall_subset_ball hs)
    rw [Metric.isClosed_closedBall.closure_eq] at ho
    refine ho (UniqueCFT.Entropy.PulseWord.Algebra.anti hT (VonNeumannAlgebra.mem_commutant_iff.mpr fun g hgT => ?_))
    exact (_root_.Set.mem_centralizer_iff.mp (UniqueCFT.Entropy.Planar.mem_dual.mp hgT) Q
      (Or.inl (_root_.Set.mem_singleton Q))).symm


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
