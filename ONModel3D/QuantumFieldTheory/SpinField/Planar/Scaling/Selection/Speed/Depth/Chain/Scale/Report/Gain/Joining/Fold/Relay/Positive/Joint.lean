module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Result

/-! The reference table, the spatially displaced fine readings and
the parent readings all live on one measured cylinder. Both signs
are chosen against the same expansion and sensor at the same time.
A single depth threshold suffices for every section of the arm. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Filter Real Critical NonGaussian Reference Recovery.Letter WordJet Network
open TreeJet (Baseline Consistent table late late_high Production)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (combine one)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Network.Flow.Mark (Book)
open Layout (Readout)
open Meet.Mixing (mean)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] {A X : Type} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : State} {ψ : RealTest} {e : Tag.Gain} {ξ τ ζ α C : ℝ}
    {m : ℕ} {l : Filter ℕ} {T : ℕ → ℕ}
    {K : Channel (width m) (A × Tag.Bits)} {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {β : Group3 →* Equiv.Perm (A × Tag.Bits)}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)}

local notation "lab" => fun i (u : A × Tag.Bits) => ζ * Tag.mark i u

set_option maxHeartbeats 900000 in
set_option maxRecDepth 6144 in
theorem joint (hν : IsFreeBoundaryState betaChi ν) (hf : Magnet.Correct ν ψ e ξ τ)
    (hζ : 0 < ζ) (hm : 1 < width m) (hc : Meet.Mixing.Interior K) (ha : Growth ν α C)
    (hp : Production l T K U) (hi : Expense.Internal l T β U)
    (hr : Respects β K) (hmark : Expense.Marked β lab)
    (hbase : ∀ s t, Baseline U s t) (hco : ∀ s t, Consistent U s t)
    (hq : ∀ s t S, Profile.base ∘ Profile.test U s t (S := S) = mean (q s t) S)
    (hv : Exchange.Forward l T K U) (hshift : Exchange.Shifted l T U) (k : ℕ) (ρ : Spacing) :
    ∃ D ≥ (1:ℝ), ∃ C₀ ≥ (1:ℝ), ∃ θ > (0:ℝ), ∃ σ > (0:ℝ), ∃ H ≥ (1:ℝ), ∃ L₀ ≥ 1,
      ∀ (b : Book κ) (N : ℕ), ∀ η > (0:ℝ), ∀ (n₀ : ℕ) (D' : ℝ), D ≤ D' → C₀ ≤ D' →
      ∀ ε > (0:ℝ), ∀ χ > (0:ℝ), χ ≤ 1/2 → ∀ (A₀ : ℝ) (P : ℕ),
      ∀ᶠ z : ℕ × ℕ in late l T,
      ∀ L ≥ L₀, ∀ {V : Sensor (A × Tag.Bits) 0 L} {W : Sensor (A × Tag.Bits) 0 (combine m L)},
        W = (Recovery.Layer.Band.Tree.one V m (Meet.Terminal.rule hc)).output →
        Exchange.Reads ν ψ e ξ τ β V (q z.1 (-(z.2:ℤ))) →
        Exchange.Reads ν ψ e ξ τ β W (q z.1 (-(z.2:ℤ)+1)) →
      ∀ {t : ℕ} {s₀ : ℝ}, TreeJet.Thick.Twin ν s₀ t n₀ z.2 → t ≤ N →
        Restore.Passive hc V z.2 s₀ →
      ∀ x : X, ‖x‖ ≤ 1 →
      ∀ {B n : ℕ} {p : Site} {R r : Spacing} {F : Flow.Frame κ} {δ : ℝ}
        (h : Layout.Context K N z.2 B n p R ρ F b δ r) (hp : ‖p‖ ≤ width m),
      (B:ℝ)^n ≤ R.val*width L → (z.2:ℝ)^(4*N+8) ≤ r.val →
      (Layout.level F.ratio r n).val ≤ (width m:ℝ)^z.2 →
      ∀ i, ∀ hi : i ≤ n,
        let Q : TreeJet.Model (↥(Layout.domain m z.2) → A × Tag.Bits) :=
          TreeJet.table (U := U) (hbase z.1 (-(z.2:ℤ))) (Layout.domain m z.2) x
        let μ := C₀ * (Layout.level F.ratio r i).val^(-θ)
        ∃ g g₁ g₀ : Readout (A × Tag.Bits) ℝ m N z.2 ρ,
        ∃ f₁ f₀ : Readout (A × Tag.Bits) Direction m N z.2 ρ,
          Restore.Resolved hν h hi V g D η ∧
          Restore.Terminal.Exact (A := A × Tag.Bits) (m := m) (j := z.2) (K := K)
            (N := N) (n := n) (i := i) h hi hp Q lab (q z.1 (-(z.2:ℤ))) (q z.1 (-(z.2:ℤ)+1)) g₁ g₀ ∧
          Restore.Terminal.Close (A := A × Tag.Bits) (m := m) (j := z.2) h hi V Q g₁ g C₀ μ ∧
          Restore.Terminal.Close (A := A × Tag.Bits) (m := m) (j := z.2) h hi V Q g₀ g C₀ μ ∧
          Terminal (A := A × Tag.Bits) (m := m) (j := z.2) (K := K) (N := N)
            (n := n) (i := i) h hi hp Q lab U z.1 x k P ε χ D' H A₀ σ g₁ g₀ f₁ f₀ := by
  obtain ⟨D,hD,C₀,hC,θ,hθ,L₁,hL₁,hreal⟩ :=
    Restore.Terminal.available (κ := κ) (A := A) hν hf ρ
  obtain ⟨σ,hσ,H,hH,L₂,_,hpos⟩ := supply (q := q) (U := U) hν hf hζ hm hc ha hp hi hr hmark hbase hco hq hv hshift k
  refine ⟨D,hD,C₀,hC,θ,hθ,σ,hσ,H,hH,max L₁ L₂,hL₁.trans (le_max_left ..),?_⟩
  intro b N η hη n₀ D' hD' hC' ε hε χ hχ hχ' A₀ P
  filter_upwards [late_high.eventually (hreal η hη b m n₀),
    hpos b ρ N D' (hD.trans hD') ε hε χ hχ hχ' A₀ P]
    with z hu hs L hL V W he hV hW t s₀ ht hN hw x hx B n p R r F δ h h₀ hB hl hr' i hi' Q μ
  obtain ⟨hl₁,hl₂⟩ := max_le_iff.mp hL
  obtain ⟨g,hg,hread⟩ := hu h hi' h₀ hB hl₁ he hV hW ht hN hw
  have hQ : TreeJet.Measured V ν Q :=
    Expense.table_measured (U := U) (S := Layout.domain m z.2) (Y := V)
      (hbase z.1 (-(z.2:ℤ))) x (hq z.1 _ _) hV.draw
  obtain ⟨g₁,g₀,hex,h₁,h₂⟩ := Restore.Terminal.ReadsBoth.choose (hread hQ ζ hζ) (zero_le_one.trans hC)
  have hstep : 1 ≤ F.ratio.val := (show (1:ℝ) ≤ 32 by norm_num).trans h.plan.large
  have hlo : (z.2:ℝ)^(4*N+8) ≤ (Layout.level F.ratio r i).val :=
    hl.trans (le_mul_of_one_le_left r.property.le (one_le_pow₀ hstep))
  have hhi : (Layout.level F.ratio r i).val ≤ (width m:ℝ)^z.2 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hstep hi') r.property.le).trans hr'
  obtain ⟨f₁,f₀,hu'⟩ := hs L hl₂ he hV hW x hx h hi' h₀ hlo hhi hex
    (fun a o => (h₁.cap a o).trans hC') (fun a o => (h₂.cap a o).trans hC')
  exact ⟨g,g₁,g₀,f₁,f₀,hg,hex,h₁,h₂,hu'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
