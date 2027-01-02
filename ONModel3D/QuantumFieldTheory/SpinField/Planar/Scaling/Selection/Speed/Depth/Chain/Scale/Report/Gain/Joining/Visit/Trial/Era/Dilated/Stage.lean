module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Dilate.Production
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Evidence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Fund
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Inputs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Supply

/-! Choose the transfer, stability and symmetry estimates on the enlarged cylinder together. The expansion still comes from the original negative layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Dilate

open Critical Filter Finset Real Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Network.Flow.Mark (Book)
open Relay.Clock (Fund Budget)
open TreeJet (Baseline Production Measured Transferable StableLaw late table)
open Lag.Puncture.Initial (Stage)
open Exchange.Cost (Rate)
open scoped Classical Topology

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1024

variable {A X κ : Type} [Fintype A] [Fintype κ] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {γ : Group3 →* Equiv.Perm A} {q : ℕ → ℤ → Letters A}
    {m C N D B k l : ℕ} {K : Channel (width m) A} {b : Book κ}
    {ν : State} {Z A₀ C₀ b₀ σ : ℝ} {g : Filter ℕ} {T : ℕ → ℕ}

structure Staged (hc : Meet.Mixing.Interior K) (γ : Group3 →* Equiv.Perm A)
    (a : Fund ν b Z A₀ C₀ b₀ B) (t : Budget a.u k l 2 σ)
    (N D j : ℕ) (A₂ : ℝ) (p : Rate k) (w : Expense.Price ν m (p.high/2))
    (Q : TreeJet.Model (↥(Relay.Layout.domain m j) → A)) : Prop where
  evidence : Epoch.Evidence K a.u D j k σ t.c A₂ Q
  transfer : Transferable K D j k (p.s j) (Wedge.tolerance k) (p.τ j) Q
  stable : StableLaw K D j k (p.s j) (Wedge.tolerance k) (p.τ j) Q
  stage : ∀ L ≥ 1, ∀ P : Sensor A 0 L, Carrier.Spin.Covariant γ (Carrier.reader P) → Measured P ν Q →
    Stage w hc γ N j k L D (p.s j) (p.τ j) Q

def AtLayer (hc : Meet.Mixing.Interior K) (γ : Group3 →* Equiv.Perm A)
    (a : Fund ν b Z A₀ C₀ b₀ B) (t : Budget a.u k l 2 σ)
    (N D j : ℕ) (A₂ : ℝ) (p : Rate k) (w : Expense.Price ν m (p.high/2))
    (U : ℤ → Expansion ℕ A X) (s : ℕ) (n : ℤ) : Prop :=
  ∀ hb : Baseline U s n, ∀ x : X, ‖x‖ ≤ 1 → Staged (m := m) hc γ a t N D j A₂ p w
    (TreeJet.table hb (Relay.Layout.domain m j) x)

private theorem at_layer_of_eq {s j : ℕ} {n n' : ℤ} {E : ℤ → Expansion ℕ A X}
    {hc : Meet.Mixing.Interior K} {a : Fund ν b Z A₀ C₀ b₀ B} {t : Budget a.u k l 2 σ}
    {A₂ : ℝ} {p : Rate k} {w : Expense.Price ν m (p.high/2)}
    (he : E n' = U n)
    (h : AtLayer hc γ a t N D j A₂ p w E s n') :
    AtLayer hc γ a t N D j A₂ p w U s n := by
  intro hb x hx
  have h₀ : Baseline E s n' := by
    unfold Baseline
    rw [he]
    exact hb
  have heq : TreeJet.table h₀ (Relay.Layout.domain m j) x =
      TreeJet.table hb (Relay.Layout.domain m j) x := by
    simp only [TreeJet.table,he]
  rw [← heq]
  exact h h₀ x hx

private theorem ordinary (hp : Production g T K U) (hi : Expense.Internal g T γ U)
    (hr : Carrier.Tier.Respects γ K) (hc : Meet.Mixing.Interior K)
    (hN : 2 ≤ N) (hD : TreeJet.Layout.budget m N ≤ D)
    (a : Fund ν b Z A₀ C₀ b₀ B) (t : Budget a.u k l 2 σ) (hσ : 0 < σ) (A₂ : ℝ)
    (p : Rate k) (w : Expense.Price ν m (p.high/2)) :
    ∀ᶠ z in late g T, AtLayer hc γ a t N D z.2 A₂ p w U z.1 (-(z.2:ℤ)) := by
  filter_upwards [Epoch.evidence hp hD a.u k hσ t.c A₂,
    hp.transferable D k p.low_pos (Wedge.tolerance_pos k) (Exchange.Cost.half k) (p.power+10),
    hp.stable D k p.low_pos (Wedge.tolerance_pos k) (p.power+10),
    hp.transferable D k p.low_pos w.tolerance w.small (p.power+10),
    TreeJet.later_iff.mpr (hi.finite k D)] with z he ht hs hw hsym hb x hx
  have hd := Relay.Layout.domain_bound (j := z.2) hD
  refine ⟨he hb x hx,ht hb x hx _,hs hb x hx _ hd,?_⟩
  intro L hL P hP hQ
  refine ⟨hN,hL,(exp_pos _).le,hD,⟨P,hP,hQ⟩,hr,?_,hw hb x hx _⟩
  intro u hu₀
  exact Expense.invariant_table x hb (hsym _ hd u hu₀ x hx)

theorem stages (hu : Exchange.Inputs g T K γ q U) (hc : Meet.Mixing.Interior K)
    (hC : 1 ≤ C) (hN : 2 ≤ N) (hD : TreeJet.Layout.budget m N ≤ D)
    (a : Fund ν b Z A₀ C₀ b₀ B) (t : Budget a.u k l 2 σ) (hσ : 0 < σ) (A₂ : ℝ)
    (p : Rate k) (w : Expense.Price ν m (p.high/2)) :
    ∀ᶠ z in late g T, AtLayer hc γ a t N D (C*z.2) A₂ p w U z.1 (-(z.2:ℤ)) := by
  have hs := ordinary (production hu.production hC) (internal hu.internal hC)
    hu.respects hc hN hD a t hσ A₂ p w
  filter_upwards [(higher hC).eventually hs] with z hz
  exact at_layer_of_eq (show (U ∘ layer C) (-((C*z.2:ℕ):ℤ)) = U (-(z.2:ℤ)) by
    rw [Function.comp_apply,exact_layer hC]) hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Dilate
end
