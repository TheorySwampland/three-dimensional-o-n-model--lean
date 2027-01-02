module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Template.Source
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use the original measured sensor on the doubled spatial depth, for all positions in every fixed exterior template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Template

open Critical Filter Finset Real Reference TreeJet WordJet NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Meet.Mixing (mean)
open Density.Outward (Place Forecast)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : State} {m c : ℕ} {α H ζ ξ τ : ℝ}
    {K : Channel (width m) (A × Tag.Bits)} {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {β : Group3 →* Equiv.Perm (A × Tag.Bits)} {l : Filter ℕ} {N T : ℕ → ℕ}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)} {ψ : RealTest} {e : Tag.Gain}

local notation "mark" => fun i (z : A × Tag.Bits) => ζ * Tag.mark i z


open Relay.Trace.Dilate (layer exact_layer higher)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 6144 in
theorem supply (hν : IsFreeBoundaryState betaChi ν) (hf : Magnet.Correct ν ψ e ξ τ)
    (hζ : 0 < ζ) (hg : Growth ν α H) (hm : 1 < width m) (hc : Meet.Mixing.Interior K)
    (h : Exchange.Inputs l T K β q U) (hmark : Expense.Marked β mark)
    (hs : Exchange.Sensors ν ψ e ξ τ hc β q l T) :
    ∃ R ≥ (3:ℝ), ∀ c ≥ 1, ∀ k : ℕ, ∀ ε ∈ Set.Ioc (0:ℝ) 1, ∀ D ≥ (0:ℝ),
      ∀ᶠ a in late l T, ∀ x : X, ‖x‖ ≤ 1 → ∀ d p, ∀ b : Place m c (2*a.2) d p,
        Leg hc mark (h.baseline a.1 (-(a.2:ℤ))) x k (Arm.test ε k a.2)
          (exp (R*a.2)) (exp (-D*a.2)) (exp (3*ε*a.2)) b := by
  let q' := fun s => q s ∘ layer 2
  have hh : 1 ≤ (2:ℕ) := by decide
  obtain ⟨R,hR,L₀,_,hu⟩ := source (q := q') hν hf hζ hg hm hc
    (Relay.Trace.Dilate.production h.production hh) (Relay.Trace.Dilate.internal h.internal hh)
    h.respects hmark (fun s i => h.baseline s (layer 2 i))
    (fun s i => h.consistent s (layer 2 i)) (fun s i => h.base s (layer 2 i))
  refine ⟨2*R,by linarith only [hR],?_⟩
  intro c hC k ε he D hD
  have hε : ε/2 ∈ Set.Ioc (0:ℝ) 1 := ⟨half_pos he.1,(half_le_self he.1.le).trans he.2⟩
  have ht := (higher hh).eventually (hu c hC k (ε/2) hε (D/2) (div_nonneg hD zero_le_two))
  have hv : ∀ᶠ a in late l T, a.2 ≤ T a.1 := by
    rw [late,eventually_inf_principal]
    exact .of_forall fun _ h => h
  filter_upwards [ht,late_stage.eventually (hs L₀),hv,late_high.eventually_ge_atTop 1]
    with z h₀ h₁ hz hj x hx d p b
  obtain ⟨L,hL,P,_,_,_,hP⟩ := h₁ (z.2-1) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ z.2 from hj)] at hP
  have he' : q' z.1 (-((2*z.2:ℕ):ℤ)) = q z.1 (-(z.2:ℤ)) := by
    rw [show q' z.1 = q z.1 ∘ layer 2 from rfl,Function.comp_apply,exact_layer hh]
  have hr : Exchange.Reads ν ψ e ξ τ β P (q' z.1 (-((2*z.2:ℕ):ℤ))) := he'.symm ▸ hP
  exact leg _ (h.baseline _ (layer 2 (-((2*z.2:ℕ):ℤ)))) b (h₀ L hL P hr x hx d p b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Template
end
