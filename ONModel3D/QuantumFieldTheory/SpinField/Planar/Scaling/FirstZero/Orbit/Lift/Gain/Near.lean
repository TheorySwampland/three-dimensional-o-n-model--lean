module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Isolate.Continuity

/-! Read a coefficient with the limiting labels held fixed at nearby
points. First choose a neighborhood of the reference words, then
refine the lattice for each pair of packets in that neighborhood. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open Cloud (Stage Packet Close value)
open Replica.Free (Dose)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {U : Tail}

theorem transfer_near_at (h : Snapshot ν S z μ U)
    {X Y : List (Point 2)} {c ε : ℝ} (hr : Readout U ν z X Y c) (hd : X.Disjoint Y)
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {A B : List (Point 2)} {P N : Stage → List Dose},
      Packet (stage U : Filter Stage) P A → Packet (stage U : Filter Stage) N B →
      Close δ A X → Close δ B Y →
        ∀ᶠ a in (stage U : Filter Stage), dist (value ν z P N a) c < ε := by
  have ht : 0 < ε/3 := by positivity
  obtain ⟨ρ,hρ,hgap⟩ := Cloud.close_gap hd
  obtain ⟨r,h₀,he⟩ := hr _ ht
  refine ⟨min ρ (r/2),lt_min hρ (half_pos h₀),?_⟩
  intro A B P N hp hn ha hb
  have hab : A.Disjoint B := by
    intro x hx hy
    have hh := hgap A B (ha.mono (min_le_left ..)) (hb.mono (min_le_left ..)) x hx x hy
    exact hρ.not_ge (hh.trans_eq (dist_self _))
  have hes : Estimate U ν z A B c (ε/3) := by
    refine ⟨r/2,half_pos h₀,fun p n hi hP hN => he p n hi ?_ ?_⟩
    · exact (hP.trans (ha.mono (min_le_right ..))).mono (add_halves r).le
    · exact (hN.trans (hb.mono (min_le_right ..))).mono (add_halves r).le
  filter_upwards [hes.transfer_on h hp hn (stage_le U) hab ht.le ht] with a hu
  rw [Real.dist_eq]
  exact hu.trans_lt (by linarith only [hε])

theorem transfer_near (h : Sample ν S z μ Δ U)
    {X Y : List (Point 2)} {c ε : ℝ} (hr : Readout U ν z X Y c) (hd : X.Disjoint Y)
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {A B : List (Point 2)} {P N : Stage → List Dose},
      Packet (stage U : Filter Stage) P A → Packet (stage U : Filter Stage) N B →
      Close δ A X → Close δ B Y →
        ∀ᶠ a in (stage U : Filter Stage), dist (value ν z P N a) c < ε :=
  transfer_near_at h.snapshot hr hd hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift
