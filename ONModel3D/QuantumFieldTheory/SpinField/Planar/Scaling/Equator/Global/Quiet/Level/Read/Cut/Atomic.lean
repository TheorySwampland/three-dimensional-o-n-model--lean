module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Detect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A finite transverse chart suffices at each pair of separated
atoms. A preparation on one disk containing twice its frame yields
finiteness for the original, possibly much larger condition. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Cut

open Critical Critical.Interaction Filter MeasureTheory Metric NonGaussian Set
open Loop.Time Rigid.Special.Axis
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Refined.Reading (Detects Atomic)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H}

local notation "M" => planeNet G.net

theorem detects (m : Seamless M) (hc : Corner.Circles G) (hr : Strong.Edge.Regional G)
    (hx : ‖x‖ = 1)
    (hp : ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 ≤ C ∧ Prepares (M (ball 0 r)) G.vacuum x C) :
    Detects M x := by
  let : Nontrivial H := ⟨x,0,fun he => by simp [he] at hx⟩
  intro d hd N S T c h
  obtain ⟨f⟩ := h.across
  obtain ⟨b,⟨g⟩⟩ := chart h.open_base f
  obtain ⟨B,_,hb⟩ := hr b g.pos f.points.card
  let r := 2*d+‖c‖
  have h₀ : 0 < r := by unfold r; positivity
  have hi : ball c (2*d) ⊆ ball 0 r := by
    intro z hz
    have he := dist_triangle z c 0
    rw [dist_zero_right,dist_zero_right] at he
    exact mem_ball_zero_iff.mpr (he.trans_lt (add_lt_add_of_lt_of_le (mem_ball.mp hz) le_rfl))
  have hs := hb N c d g S _ h.open_left h.inner h.left isOpen_ball
    (Price.dual_disk m hc 0 h₀) hi
  obtain ⟨C,hC,he⟩ := hp r h₀
  have hf := hs.charge (slit_prepared hC he) hx
  have hN := Strong.Opening.separate_frame m h.open_base isOpen_ball (Refined.Cell.disk m c hd)
  have hT : M T ≤ (M (ball c d)).commutant :=
    m.planar.locality (disjoint_compl_left.mono h.outer ball_subset_closedBall)
  have hQ := join_le.mpr ⟨hN,hT.trans (le_join_right _ _)⟩
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((chargeAt_le_of_interval hx (m.planar.isotone inter_subset_left) hQ
      (m.planar.locality h.left) hs.apart).trans hf)

theorem atomic_of_prepared (m : Seamless M) (hc : Corner.Circles G)
    (hr : Strong.Edge.Regional G) (hΩ : ‖G.vacuum‖ = 1)
    {ξ : ℝ → H} (hx : ∀ T, ‖ξ T‖ = 1) {Δ : ℝ}
    (hp : ∀ T : ℝ, 1 ≤ T → ∀ r : ℝ, 0 < r →
      Prepares (M (ball 0 r)) G.vacuum (ξ T) (diskCost Δ r*T^4)) : Atomic G ξ := by
  let : Nontrivial H := ⟨G.vacuum,0,fun he => by simp [he] at hΩ⟩
  refine ⟨detects m hc hr hΩ ?_,?_⟩
  · intro r _
    refine ⟨0,le_rfl,?_⟩
    intro k _
    refine ⟨1,one_mem _,?_,?_⟩
    · rw [norm_one]
      exact Real.one_le_exp (Nat.cast_nonneg _)
    simp
  filter_upwards [eventually_ge_atTop 1] with T hT
  exact detects m hc hr (hx T) fun r hr' =>
    ⟨_,mul_nonneg (diskCost_pos Δ r).le (by positivity),hp T hT r hr'⟩

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2}

theorem atomic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P (fun G ξ _ _ => Atomic G ξ) := by
  intro hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  have hg := Corner.circles hν hS hp hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hr := regional hν hS hp hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  have he := prepares_source hν hS hp hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  let q := MagneticNet.Disk.source hν hS ha hl hn hu hW ht (fun n => Real.exp_neg (t n)) K
  exact atomic_of_prepared ⟨q.planar,q.circles⟩ hg hr q.unit (fun _ => Sphere.vector_norm ..) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Cut
