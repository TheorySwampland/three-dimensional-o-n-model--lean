module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Far.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Slot.Value

/-! Positions of one moving point in front of a fixed configuration, and weights that
vanish near the fixed points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open Smooth (Available Label Mesh Region separated positions neutral insertionInput kernel Grid.point sites)
open UniqueCFT.Rigidity.Profile (Vector)
open Letter.Packet.Field.Low (Outer Inner)
open Product (joint)

variable {q : ℕ}

def front (x : Vector) (y : Region q) : Region (q+1) :=
  fun j => (Fin.cons x (positions y) : Fin (q+1) → Vector) j.1 j.2

theorem front_continuous (y : Region q) : Continuous fun x => front x y := by
  refine continuous_pi fun j => ?_
  obtain ⟨i,k⟩ := j
  refine Fin.cases ?_ (fun i => ?_) i
  · exact continuous_apply k
  · exact continuous_const

theorem front_separated {x : Vector} {y : Region q} (hy : y ∈ separated q)
    (hx : ∀ i, x ≠ positions y i) : front x y ∈ separated (q+1) := by
  have hp : positions (front x y) = Fin.cons x (positions y) := rfl
  change Function.Injective (positions (front x y))
  rw [hp,Fin.cons_injective_iff]
  exact ⟨fun ⟨i,hi⟩ => hx i hi.symm,hy⟩

/-- A bounded continuous weight without mass near the points of a configuration. -/
structure Shielded (W : Vector → ℝ) (y : Region q) : Prop where
  continuous : Continuous W
  bounded : ∃ C, ∀ x, |W x| ≤ C
  zero : ∃ η > (0:ℝ), ∀ x i, ‖x-positions y i‖ < η → W x = 0

theorem Shielded.product {W : Vector → ℝ} {y : Region q} (h : Shielded W y) (hy : y ∈ separated q)
    {F : Region (q+1) → ℝ} (hF : ContinuousOn F (separated (q+1))) :
    Continuous fun x => W x*F (front x y) := by
  obtain ⟨η,hη,hz⟩ := h.zero
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : ∃ i, x = positions y i
  · obtain ⟨i,rfl⟩ := hx
    have h₀ : (fun x => W x*F (front x y)) =ᶠ[𝓝 (positions y i)] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds _ hη] with u hu
      rw [hz u i (by rwa [Metric.mem_ball,dist_eq_norm] at hu),zero_mul]
    exact continuousAt_const.congr h₀.symm
  · have hs := front_separated hy (not_exists.mp hx)
    exact h.continuous.continuousAt.mul (ContinuousAt.comp (f := fun x => front x y) (x := x)
      (hF.continuousAt (Smooth.open_separated.mem_nhds hs)) (front_continuous y).continuousAt)

def shell (Λ η : ℝ) (y : Region q) : Set (Region (q+1)) :=
  (fun x => front x y) '' {x | ‖x‖ ≤ Λ ∧ ∀ i, η ≤ ‖x-positions y i‖}

theorem shell_compact (Λ η : ℝ) (y : Region q) : IsCompact (shell Λ η y) := by
  refine IsCompact.image ?_ (front_continuous y)
  have h₁ : IsCompact {x : Vector | ‖x‖ ≤ Λ} := by
    simpa only [Metric.closedBall,dist_zero_right] using isCompact_closedBall (0:Vector) Λ
  have h₂ : IsClosed {x : Vector | ∀ i, η ≤ ‖x-positions y i‖} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
  exact h₁.inter_right h₂

theorem shell_separated {Λ η : ℝ} (hη : 0 < η) {y : Region q} (hy : y ∈ separated q) :
    shell Λ η y ⊆ separated (q+1) := by
  rintro _ ⟨x,⟨_,hx⟩,rfl⟩
  refine front_separated hy fun i hi => ?_
  have := hx i
  rw [hi,sub_self,norm_zero] at this
  exact hη.not_ge this

/-- The configuration at depth n behind one free site. -/
def behind (m t₀ : ℕ) (y : Fin q → Site) (n : ℕ) : Fin q → Site := fun i => (width m)^(n-t₀) • y i

theorem front_point {t₀ n : ℕ} (hn : t₀ ≤ n) (y : Fin q → Site) (u : Site) :
    Grid.point (width m) n (meshOf (Fin.cons u (behind m t₀ y n))) =
      front (Grid.point (width m) n u) (Grid.point (width m) t₀ (meshOf y)) := by
  have hw : 0 < width m := Stress.Fixed.Construction.Mesh.Root.Block.width_pos m
  funext j
  obtain ⟨i,k⟩ := j
  refine Fin.cases rfl (fun i => ?_) i
  have h := congrFun (Smooth.Grid.point_dilate_add hw t₀ (n-t₀) (meshOf y)) (i,k)
  rw [Nat.add_sub_cancel' hn] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
