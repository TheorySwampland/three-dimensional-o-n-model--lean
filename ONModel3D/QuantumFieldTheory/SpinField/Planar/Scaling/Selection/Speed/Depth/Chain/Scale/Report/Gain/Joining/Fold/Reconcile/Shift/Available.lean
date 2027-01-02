module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Shift.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Supply

/-! Both observations come from the prescribed sensor and its actual one-step output. The starting level does not depend on the fine cylinder position, the direction, or the length of the word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Shift

open Filter Real Critical NonGaussian Reference Recovery.Letter WordJet Network
open TreeJet (Baseline Consistent table late late_high Production)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Network.Flow.Mark (Book)
open Meet.Mixing (mean)
open Relay.Positive (inner Priced)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : State} {ψ : RealTest} {e : Tag.Gain} {ξ τ ζ α C : ℝ}
    {m : ℕ} {l : Filter ℕ} {T : ℕ → ℕ}
    {K : Channel (width m) (A × Tag.Bits)} {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {β : Group3 →* Equiv.Perm (A × Tag.Bits)}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)}

local notation "lab" => fun i (u : A × Tag.Bits) => ζ * Tag.mark i u

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
theorem available (hν : IsFreeBoundaryState betaChi ν) (hf : Magnet.Correct ν ψ e ξ τ)
    (hζ : 0 < ζ) (hm : 1 < width m) (hc : Meet.Mixing.Interior K) (ha : Growth ν α C)
    (hp : Production l T K U) (hi : Expense.Internal l T β U)
    (hr : Respects β K) (hmark : Expense.Marked β lab)
    (hbase : ∀ s t, Baseline U s t) (hco : ∀ s t, Consistent U s t)
    (hq : ∀ s t S, Profile.base ∘ Profile.test U s t (S := S) = mean (q s t) S)
    (hv : Exchange.Forward l T K U) (hshift : Exchange.Shifted l T U)
    (k P : ℕ) (ρ : Spacing)
    (fee bound : ℝ → ℝ → ℝ)
    (hbound : ∀ d c, 0 < d → 0 < c → 0 < bound d c) :
    ∃ L₀ ≥ 1, ∃ n₀ : ℕ, ∃ p : Exchange.Cost.Rate k,
    fee p.decay p.cap ≤ p.power ∧ p.low ≤ bound p.decay p.cap ∧
    ∀ᶠ z : ℕ × ℕ in late l T,
      ∀ L ≥ L₀, ∀ {V : Sensor (A × Tag.Bits) 0 L} {W : Sensor (A × Tag.Bits) 0 (combine m L)},
        W = (Recovery.Layer.Band.Tree.one V m (Meet.Terminal.rule hc)).output →
        Exchange.Reads ν ψ e ξ τ β V (q z.1 (-(z.2:ℤ))) →
        Exchange.Reads ν ψ e ξ τ β W (q z.1 (-(z.2:ℤ)+1)) →
      ∀ x : X, ‖x‖ ≤ 1 →
        Calibrated (m := m) (j := z.2) (s := z.1) (U := U)
          hc (hbase z.1 (-(z.2:ℤ))) lab x p n₀ P ρ := by
  obtain ⟨L₁,hL₁,n₁,_,M,hM,hpr⟩ := Relay.Positive.prices (q := q) (U := U)
    hν hf hζ ha hm hc hp hi hr hmark hbase hco hq
  obtain ⟨L₂,_,n₂,_,hsg⟩ := Relay.Positive.markers (A := A) hν hc hf hm hζ
  obtain ⟨H,hH,hrel,Z,hZ,hz,p,w,G,hcap,hfee,hbound',ht⟩ :=
    rate ha hm hc β lab M k P ρ fee bound hbound
  refine ⟨max L₁ L₂,hL₁.trans (le_max_left ..),max n₁ n₂,p,hfee,hbound',?_⟩
  have ha₀ := Relay.Positive.access (t := p) hp hc hr hi hv hshift w 1
  have hy₁ := hpr k p.high p.positive
  have hy₀ := Relay.Positive.previous (f := fun s j u =>
    Priced ν ψ e ξ τ ζ β U (q s u) m L₁ n₁ k p.high M s j) hy₁
  filter_upwards [late_high.eventually ht,ha₀,hy₁,hy₀,late_high.eventually (eventually_ge_atTop 1)]
    with z hu hacc hy hy' hj L hL V W he hV hW x hx
  obtain ⟨hterm,hproj,hlate,hsmall⟩ := hu
  obtain ⟨hl₁,hl₂⟩ := max_le_iff.mp hL
  have hw := Relay.Positive.row (x := x) (n₀ := max n₁ n₂) (P := V) (P' := W)
    (q₁ := q z.1 (-(z.2:ℤ))) (q₀ := q z.1 (-(z.2:ℤ)+1))
    hacc (hbase z.1 _) (hq z.1 _ _) hx hj hy hy' hL₁ hl₁
    (le_max_left n₁ n₂) hV hW (by
      intro hQ n' n'' hd h₁ h₂ u u' h₀ h₃
      exact hsg L hl₂ he hV hW hQ ((le_max_right ..).trans hd) h₁ h₂ h₀ h₃)
  exact calibrated (m := m) (U := U) (s := z.1) (j := z.2) (N := 1) (x := x)
    (q₁ := q z.1 (-(z.2:ℤ))) (q₀ := q z.1 (-(z.2:ℤ)+1))
    hc (hbase _ _) (hbase _ _) (hco _ _) (hco _ _) (hq _ _) (hq _ _)
    ha (zero_le_one.trans hM) hH hrel hmark hZ hz hcap hterm hproj hlate hw hsmall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Shift
end
