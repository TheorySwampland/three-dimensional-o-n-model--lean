module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Perturb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Ticket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Inset.Into

/-! Pass the unmodified centered forward defect to the interior source with zero translation cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact

open Selection.Speed.Depth.Radial.Magnetic.Actual
open Filter Finset Reference MeasureTheory
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects average Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Adjacent ValidStep)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Relative (variation)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Update (Layers Invariant)
open Residual (slice after Rep)
open scoped Classical RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2
local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A} {r : Route A (Word A m)}
    {μ : Schedule} {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l : Filter ℕ} {y : ℕ → ℝ} {S : ℕ → ℕ}
    {p q : Time → Letters A} {hp : ∀ i, Lower (p i) κ} {hq : ∀ i, Lower (q i) κ}
    {hh : ∀ i, Homogeneous (q i)} {V : Time → Layers A} {N : ℕ} {D : Detector A X}
    {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}

open Residual (scale_slice on_slice time_limit absorb_nat)
open Reverse (Cost)

variable {H : Time → Layers A} {F : ∀ s : Time, Reverse.Row A (S s.1)}
    {T : ∀ s : Time, Update.Power.Pair A (S s.1)} {k j n : ℕ} {B : ℝ}

open Meet (depth)
open Actual.Stream (dual)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Spans Step Start Inputs)
open Residual (reach_pos)
open scoped Topology

variable {g : Filter ℕ} {Z : ℕ → Letters A} {L : ℕ} {a t : ℕ → ℕ}
    {G : ∀ s : Time, Reverse.Row A (S s.1)} {U : Time → Layers A}
    {b c d e : ℝ} {u v f M : ℕ}

open Chain.Scale.Report.Gain.Carrier.Tier (constant_shifts)
open Chain.Scale.Report.Gain.Carrier.Spin (Admissible)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)

theorem step {p z : Letters A} {U V : Layers A}
    (hm : 2*k ≤ M) (hk : 1 ≤ k) (hd : 0 < d) (he : 0 < e)
    (hK : Respects β K) (hs : Symmetric β p) (ht : Symmetric β z)
    (hp : ∀ R x, 0 < entries p R x) (hz : ∀ R x, 0 < entries z R x)
    (hU : Decays p (2*M) d 1 U) (hV : Decays z (2*M) d 1 V)
    (hi : Invariant β U) (hj : Invariant β V)
    (h : ∀ (hh : Homogeneous p) (h : K.push p = z),
      Source.Bound z M e c (summed z V - advance hh hp h (summed p U))) :
    Step β K p z U V k M e (c+c) e 0 := by
  intro hh hz' _ hpush
  have hM : 1 ≤ M := by omega
  let X := summed z V - advance hh hp hpush (summed p U)
  have hr : Rep hz' M e c e 0 X := by
    obtain ⟨W,hW,hX⟩ := h hh hpush
    refine ⟨W,hW,?_⟩
    have h₀ := constant_shifts (d := e) hz' (by omega : 1 ≤ 2*M) 0
    rw [zero_smul] at h₀
    rw [hX]
    unfold X
    rw [sub_self]
    exact h₀
  obtain ⟨W,hw,hW⟩ := hr.admissible ht hK hz hM he he (by
    unfold X
    rw [map_sub,hs.project_advance hK ht,Residual.fixed hz hM hd ht hK hV hj,
      Residual.fixed hp hM hd hs hK hU hi])
  refine ⟨W,hw,?_⟩
  rw [sub_add_eq_sub_sub]
  exact hW.mono (by omega) le_rfl le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact
end
