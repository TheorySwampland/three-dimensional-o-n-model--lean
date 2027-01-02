module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Domain.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Supply
import Mathlib.Tactic.Linarith

/-! Supply the translation, color and truncation bounds on the same enlarged table. Its size multiplier is fixed before invoking any of the estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial

open Critical Filter Finset PowerSeries WordJet TreeJet Reference
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Letter (Word)
open Relay.Layout (size)
open Real (exp)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m k : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {l : Filter ℕ} {T : ℕ → ℕ} {τ : ℝ}

theorem fees (M : ℝ) :
    ∀ᶠ j : ℕ in atTop, exp (-(M+1)*j) + exp (-(M+1)*j) ≤ exp (-M*j) := by
  filter_upwards [Translate.absorb_three M] with j hj
  linarith only [hj,(Real.exp_pos (-(M+1)*j)).le]

def Window (A : Type) [Fintype A] (β : Group3 →* Equiv.Perm A)
    (k j N : ℕ) (Q : TreeJet.Model (↥(box N) → A)) (V : Word A (j^2) → Direction)
    (M H τ : ℝ) : Prop :=
  (∀ g : Group3, g.1 = 1 → Expense.Invariant Q k (Expense.action β (box N) g)) ∧
  Fixed β k V ∧
  Transfer Q V k N (exp (H*j)) (exp (-(M+1+1)*j)) ∧
  ∀ c : Site, ∀ hc : StatisticalMechanics.move c (box (j^2)) ⊆ box N,
    ∀ O : (↥(box N) → A) → Direction, (∀ b, testNorm k 1 (O b) ≤ exp (H*j)) →
      testNorm k 1 (Q.law (O * Relay.center Q (V ∘ crop hc)) -
        Q.law (O * Relay.center Q ((Relay.Truncate.cut k (exp (τ*j)) ∘ V) ∘ crop hc))) ≤
        exp (-(M+1)*j)

def budget (m c : ℕ) : ℕ := max 10 (Endcap.Domain.budget (TreeJet.Layout.budget m 1) c)

theorem radius (m c j : ℕ) : (size m (c*j):ℝ) ≤ exp (budget m c*(j:ℝ)) :=
  (Relay.Layout.size_bound (m := m) (j := c*j) (N := 1) le_rfl).trans
    ((Endcap.Domain.extent (TreeJet.Layout.budget m 1) c j).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right ..))
        (Nat.cast_nonneg _))))

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : ℕ × ℕ → Letters A} {V : ∀ (_ : ℕ) (j : ℕ), X → X → Word A (j^2) → Direction}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem visit (hs : Base.Sample l T K mark U q V k) (hc : ∀ s n, Consistent U s n)
    (hi : Expense.Internal l T β U) (ht : Exchange.Shifted l T U)
    (hv : ∀ d ≥ 2, ∀ ε > (0:ℝ), ∀ᶠ z : ℕ × ℕ in late l T,
      ∀ x : X, ‖x‖ ≤ 1 → ∀ y : X, ‖y‖ ≤ 1 →
        Potential.Posterior.Envelope (q z) k (2*d) (exp (ε*z.2)) (V z.1 z.2 x y))
    (hf : ∀ᶠ z : ℕ × ℕ in late l T, ∀ x : X, ‖x‖ ≤ 1 → ∀ y : X, ‖y‖ ≤ 1 →
      Fixed β k (V z.1 z.2 x y)) (c : ℕ) (M H : ℝ) (hτ : 0 < τ) :
    ∀ᶠ z : ℕ × ℕ in late l T, ∀ x : X, ‖x‖ ≤ 1 → ∀ y : X, ‖y‖ ≤ 1 →
      Window A β k z.2 (size m (c*z.2))
        (table (hs.baseline z.1 (-(z.2:ℤ))) (box (size m (c*z.2))) x)
        (V z.1 z.2 x y) M H τ := by
  obtain ⟨D,hD,hp⟩ := Endcap.Domain.broad hs.price c k
  obtain ⟨r,hr,hr'⟩ := transfer (U := U) k D H (M+1+1) hD.le
  obtain ⟨t,ht₀,ht'⟩ := Relay.Truncate.visit hτ k D H (M+1)
  let B := budget m c
  filter_upwards [hp,late_high.eventually hr',late_high.eventually ht',
    hv r hr (1/2) (by norm_num),hv t ht₀ (τ/2) (half_pos hτ),hf,
    later_iff.mpr (hi.finite k B),ht k B (3+D+H+(M+1+1))]
    with z hp hr' ht' hv₁ hv₂ hf hi ht x hx y hy
  let S := box (size m (c*z.2))
  let h := hs.baseline z.1 (-(z.2:ℤ))
  let Q := table h S x
  have hN := radius m c z.2
  have hS : S ⊆ box ⌈exp (B*(z.2:ℝ))⌉₊ :=
    Critical.Cut.box_subset (Nat.cast_le.mp (hN.trans (Nat.le_ceil _)))
  have hm : Exchange.Lift.Move U z.1 (-(z.2:ℤ)) x S k (size m (c*z.2))
      (exp (-(3+D+H+(M+1+1))*z.2)) :=
    fun a ha => ht x hx S hS a (ha.trans hN)
  have hpos (D : Finset Site) (a : ↥D → A) : 0 < entries (q z) D a :=
    (h.1 D a).trans_eq (hs.actual z D a)
  have hb := Base.base h (hs.actual z) S x
  refine ⟨fun g hg => Expense.invariant_table x h (hi _ hS g hg x hx),hf x hx y hy,
    hr' h (hc _ _) hm _ hpos (hs.hom z) hb (hp h x hx) (hv₁ x hx y hy),?_⟩
  exact fun _ hz O ho => ht' Q _ O hpos (hs.hom z) hb hz (hp h x hx) (hv₂ x hx y hy) ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial
end
