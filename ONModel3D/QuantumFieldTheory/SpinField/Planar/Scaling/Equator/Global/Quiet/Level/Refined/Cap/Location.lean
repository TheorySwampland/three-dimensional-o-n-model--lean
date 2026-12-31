module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dyadic.Actual
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! The two polar caps and the first disk of the moving tube share
the same admissible sequence of spacings. None is a hemisphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap

open Set Metric Filter Real
open Loop (patch)
open Loop.Ratio (radius)
open Refined.Surface (State)
open Refined.Dyadic (step region Choices)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_one)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {F : ℝ → ℝ} {Δ T : ℝ}
    {t : ℝ × ℝ → ℝ} {z : ℝ × ℝ}

inductive Location where
  | north
  | south
  | first

namespace Location

def disk : Location → ℝ → Set ℂ
  | north => Physical.core
  | south => Physical.hull
  | first => Physical.arc 0 0

def angle : Location → ℝ × ℝ → ℝ
  | north, z => z.1 - z.2
  | south, z => z.1 + z.2
  | first, z => z.2

variable (i : Location)

theorem range (hz : z ∈ patch) : i.angle z ∈ Icc (2/5:ℝ) (11/5) := by
  apply Loop.cap_mem hz
  cases i <;> simp [angle]

theorem interior (hz : z ∈ patch) : i.angle z ∈ Ioo 0 π := by
  have hr := i.range hz
  exact ⟨by linarith only [hr.1],by linarith only [hr.2,pi_gt_three]⟩

theorem nonzero (hz : z ∈ patch) : cos (i.angle z) ≠ 0 := by
  have hr := i.interior hz
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hz
  cases i <;> simp only [angle] at hr ⊢
  · exact (cos_pos_of_mem_Ioo ⟨by linarith only [hr.1,pi_pos],by linarith only [h₂,h₃]⟩).ne'
  · exact (cos_neg_of_pi_div_two_lt_of_lt (by linarith only [h₁,h₃])
      (by linarith only [hr.2,pi_pos])).ne
  exact (cos_pos_of_mem_Ioo ⟨by linarith only [hr.1,pi_pos],by linarith only [h₄,pi_gt_three]⟩).ne'

theorem window (hz : z ∈ patch) : Window (radius z) (i.disk (radius z)) := by
  cases i
  · exact Window.core (ratio_mem hz)
  · exact Window.hull (ratio_mem hz)
  exact Window.arc (ratio_mem hz) _ _

theorem budget (hz : z ∈ patch) (ht : Choices G x t) :
    Surface.Budget (Table.net G z) x G.vacuum (radius z) (step (t z)) (i.disk (radius z)) := by
  obtain ⟨_,hr,hb⟩ := ht _ hz
  cases i
  · exact hr.2 1 one_pos _ (.inl rfl)
  · exact hr.2 1 one_pos _ (.inr (.inl rfl))
  exact hb

theorem turn (hg : Corner.Rotations G ξ) (hz : z ∈ patch) :
    ∃ U : Motion H, U G.vacuum = G.vacuum ∧ (∀ T, U (ξ T) = ξ T) ∧
      conjugate U (planeNet G.net (ball 0 (Corner.Shape.radius (i.angle z)))) =
        Table.net G z (i.disk (radius z)) := by
  cases i
  · refine ⟨1,rfl,fun _ => rfl,?_⟩
    rw [conjugate_one,disk,Table.net,placed,Table.core_eq hz]
    rfl
  · refine ⟨1,rfl,fun _ => rfl,?_⟩
    rw [conjugate_one,disk,Table.net,placed,Table.hull_eq hz]
    rfl
  exact first_rotation hg hz.1 hz.2

def measured (G : Ground H) (x : H) (t : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : Prop :=
  Accurate (Table.net G z) x G.vacuum (radius z) (step (t z)) (i.disk (radius z)) (i.angle z)

theorem value [TopologicalSpace.SeparableSpace H]
    (h : State G (ξ T) (orbit z)) (hx : ‖ξ T‖ = 1) (hz : z ∈ patch) (ht : Choices G (ξ T) t)
    (hp : MirrorCap.Paired G ξ) (hg : Corner.Rotations G ξ)
    (hy : ∀ r ∈ Icc (2/5:ℝ) (11/5), excess G ξ F Δ T r = excess G ξ F Δ T (π-r))
    (ha : i.measured G (ξ T) t z) :
    region G (ξ T) t z (i.disk (radius z)) = capEnergy F Δ T (i.angle z) := by
  obtain ⟨U,hU,hξ,hm⟩ := i.turn hg hz
  exact read h hx (i.window hz) (i.budget hz ht) hp (i.interior hz) (i.nonzero hz)
    U hU (hξ T) hm (hy _ (i.range hz)) ha

end Location
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap
end
