module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Paired.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Paired.Finish
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Outward.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Outward.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fix the raw point price before the order, aperture and accuracy. The signed table on the larger domain uses the same baseline and physical channel as both predictions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Paired

open Critical Filter Finset Real Reference TreeJet WordJet NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open scoped Classical Topology

structure Input {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m j s : ℕ} {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    (hc : Meet.Mixing.Interior K) (mark : Fin 2 → A → ℝ)
    (hb : Baseline U s (-(j:ℤ))) (x : X) (c n k P : ℕ) (ε B H G : ℝ) : Prop where
  mult : 1 ≤ c
  room : 16*width m*(2*c)^4 ≤ Nat.sqrt (Contact.sizeBox m * width m^j)
  depth : 4 ≤ exp (3*ε*j)
  stable : StableLaw K (TreeJet.Layout.budget m n) (2*c*j) k (Arm.test ε k j) 1
    (exp (-demand B G P*j)) (table hb (Relay.Layout.domain m (c*j)) x)
  point : ∀ d p, ∀ a : Outward.Place m c j d p, Outward.Forecast hc mark hb x k ε H
    (demand B G P) a

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : State} {m : ℕ} {α H ζ ξ τ : ℝ}
    {K : Channel (width m) (A × Tag.Bits)} {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {β : Group3 →* Equiv.Perm (A × Tag.Bits)} {l : Filter ℕ} {N T : ℕ → ℕ}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)} {ψ : RealTest} {e : Tag.Gain}

local notation "mark" => fun i (z : A × Tag.Bits) => ζ * Tag.mark i z

set_option maxHeartbeats 2500000 in
theorem available (hν : IsFreeBoundaryState betaChi ν) (hf : Magnet.Correct ν ψ e ξ τ)
    (hζ : 0 < ζ) (hg : Growth ν α H) (hm : 1 < width m) (hc : Meet.Mixing.Interior K)
    (h : Exchange.Inputs l T K β q U) (hmark : Expense.Marked β mark)
    (hs : Exchange.Sensors ν ψ e ξ τ hc β q l N)
    (ht : ∀ᶠ s in l, T s ≤ N s) :
    ∃ R ≥ (3:ℝ), ∀ c ≥ 1, ∀ n k P : ℕ, ∀ ε ∈ Set.Ioc (0:ℝ) 1, ∀ B ≥ (1:ℝ),
      ∀ G ≥ R, ∀ᶠ a in late l T, ∀ x, ‖x‖ ≤ 1 →
        Input hc mark (h.baseline a.1 (-(a.2:ℤ))) x c n k P ε B R G := by
  obtain ⟨R,hR,hp⟩ := Outward.result hν hf hζ hg hm hc h hmark hs ht
  refine ⟨R,hR,?_⟩
  intro c hc₀ n k P ε hε B hB G hG
  let b := TreeJet.Layout.budget m n
  have hh : 0 ≤ demand B G P := by unfold demand; linarith only [hR,hB,hG,Nat.cast_nonneg (α := ℝ) P]
  have hz := Lag.Endcap.Domain.stable h.production (show 1 ≤ 2*c by omega) b k hε.1 one_pos
    (demand B G P)
  have he : 0 < 3*ε := mul_pos (by norm_num) hε.1
  filter_upwards [hp c hc₀ k ε hε _ hh,hz,late_high.eventually (Outward.enough hm c),
    late_high.eventually (Leaf.absorb he 4)] with a hp hz hr he x hx
  refine ⟨hc₀,hr,he,hz _ x hx _ ?_,hp x hx⟩
  refine (Relay.Layout.domain_bound (N := n) le_rfl).trans (Critical.Cut.box_subset
    (Nat.ceil_mono (exp_le_exp.mpr ?_)))
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by rw [mul_assoc 2]; omega))
    (Nat.cast_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Paired
end
