module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Inset.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Inset.Into
import Mathlib.Tactic.Positivity

/-! Apply the joint estimate to a single choice of input moments
after fixing the desired interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Inset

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
open scoped Classical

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
open Actual.Stream (Ready Ticket dual)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Spans Step Start Inputs)
open Residual (reach_pos)
open scoped Topology

variable {g : Filter ℕ} {Z : ℕ → Letters A} {L : ℕ} {a t : ℕ → ℕ}
    {G : ∀ s : Time, Reverse.Row A (S s.1)} {U : Time → Layers A}
    {b c d e : ℝ} {u v f M : ℕ}

open Meet.Green (discount discount_pos)
open Residual (reach)
open Critical
open Selection.Letter.Packet.Field (Model)

variable {Q : FieldLaw 2} {Δ : ℝ} {w : Model Q Δ m A} {R : ℕ} {γ C d₀ : ℝ}
    {a₀ : ℕ}

variable [l.NeBot] [CompleteSpace X]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem improve (W : Physical.System ν w g Z D ε L)
    (route : RouteTo ν w.interior κ ε L g Z l y q S)
    (hv : Lower w.q κ) (ho : (0:Site) ∉ w.K.cell) (hm : 0 < m)
    (hs : ∀ s, W.N ≤ S s) (hy : PositiveScale l y)
    (hx : ∀ᶠ s in l, atCenter D W.sites S hs y G n s ≤ y s^2)
    (hk : 2 ≤ k) (hB : 0 < B)
    (ready : ∀ M ≥ 2*k, ∀ B > (0:ℝ), Ready w.U.letter w.interior hκ l y hq hh S V H G k M n B) :
    Gained l y hh S V H G k n B := by
  let _ := W.finite
  obtain ⟨η,hη,J,hJ,step⟩ := W.interior
  obtain ⟨γ,hγ,h⟩ := step W.builds W.positive w.interior hκ hv ho hm hη k hk
    ((1/4)/B) (by positivity)
  obtain ⟨R₀,hR₀⟩ := exists_nat_ge (2*B)
  obtain ⟨R,hR,N₀,h⟩ := h R₀
  have hM : 2*k ≤ (N₀+1)*(2*k) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  obtain ⟨U,f,hf,d,hd,b,hb,c,hc,e,he,u,v,ht⟩ := ready _ hM _ (reach_pos R)
  obtain ⟨d₀,hd₀,hdd,h⟩ := h _ (lt_min hd hc) _ (lt_min hd he) d hd
  obtain ⟨a₀,h⟩ := h v
  obtain ⟨a,ha,hw,hp⟩ := route.enter R
  let t := depth y R
  have hq' (s i : ℕ) : Lower (chain Z (a s) i) κ := route.lower _
  have hh' (s i : ℕ) : Homogeneous (chain Z (a s) i) := route.homogeneous _
  have ht' := Residual.into hy ht
  obtain ⟨C,hC,hout⟩ := h (K := t) (a' := a) (a := f) (P := 1) (T := 1)
    (V := fun s i => U (pos (t s) s i)) (G := fun s i => dual y n S G (pos (t s) s i))
    hq' hh' hs one_pos one_pos (show (0:ℝ) < 1+1 by norm_num) hf hy rfl
    (hp.mono fun _ h => h.1) ha (fun _ => rfl)
    (by
      filter_upwards [hp,ht',hy.pos] with s hs ht hz
      exact inputs hs.2 ht rfl hz)
    (by
      filter_upwards [hp,ht'] with s hs ht i hi
      exact (field hs.2 ht i hi).mono le_rfl hdd le_rfl)
    (by
      filter_upwards [hp,ht'] with s hs ht
      exact row hs.2 ht)
    (by
      filter_upwards [hp,ht'] with s hs ht
      exact error hs.2 ht (hq' s))
    (hw.lower hJ)
    (by
      filter_upwards [hx,hy.pos,hy.zero.eventually_le_const one_pos] with s hx hz hu
      rw [at_origin D W.sites hs n s (t s) y G]
      exact hx.trans (pow_le_one₀ hz.le hu))
  refine output (a₀ := a₀) hy hγ.1 ((le_div_iff₀ hB).mp hγ.2) hC (by omega) hd₀ hb
    (hR₀.trans (Nat.cast_le.mpr hR)) ht hx ?_
  filter_upwards [hout,hp] with s hh₁ hp i hi
  have hout := hh₁ i hi
  dsimp only at hout
  rw [at_origin D W.sites hs n s (t s) y G] at hout
  exact change_law (hh' s i) (hh _) (hp.2 i (by omega)).symm hout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Inset
end
