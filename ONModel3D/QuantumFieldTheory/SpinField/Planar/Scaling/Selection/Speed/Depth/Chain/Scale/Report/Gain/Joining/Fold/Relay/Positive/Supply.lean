module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Deliver
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Choice

/-! Uniform signed terminal readings along the real visit. The cost
and decay precede the book, test radius, moment order and requested
accuracy for removing the reports. The two readings use the original
child and parent inputs at the same time and in the same direction. -/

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

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : State} {ψ : RealTest} {e : Tag.Gain} {ξ τ ζ α C : ℝ}
    {m : ℕ} {l : Filter ℕ} {T : ℕ → ℕ}
    {K : Channel (width m) (A × Tag.Bits)} {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {β : Group3 →* Equiv.Perm (A × Tag.Bits)}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)}

local notation "lab" => fun i (u : A × Tag.Bits) => ζ * Tag.mark i u

set_option maxHeartbeats 900000 in
set_option maxRecDepth 6144 in
theorem supply (hν : IsFreeBoundaryState betaChi ν) (hf : Magnet.Correct ν ψ e ξ τ)
    (hζ : 0 < ζ) (hm : 1 < width m) (hc : Meet.Mixing.Interior K) (ha : Growth ν α C)
    (hp : Production l T K U) (hi : Expense.Internal l T β U)
    (hr : Respects β K) (hmark : Expense.Marked β lab)
    (hbase : ∀ s t, Baseline U s t) (hco : ∀ s t, Consistent U s t)
    (hq : ∀ s t S, Profile.base ∘ Profile.test U s t (S := S) = mean (q s t) S)
    (hv : Exchange.Forward l T K U) (hshift : Exchange.Shifted l T U) (k : ℕ) :
    ∃ σ > (0:ℝ), ∃ H ≥ (1:ℝ), ∃ L₀ ≥ 1,
      ∀ {κ : Type} [Fintype κ] (b : Book κ) (ρ : Spacing) (N : ℕ),
      ∀ D ≥ (1:ℝ), ∀ ε > (0:ℝ), ∀ χ > (0:ℝ), χ ≤ 1/2 → ∀ (A₀ : ℝ) (P : ℕ),
      ∀ᶠ z : ℕ × ℕ in late l T,
      ∀ L ≥ L₀, ∀ {V : Sensor (A × Tag.Bits) 0 L} {W : Sensor (A × Tag.Bits) 0 (combine m L)},
        W = (Recovery.Layer.Band.Tree.one V m (Meet.Terminal.rule hc)).output →
        Exchange.Reads ν ψ e ξ τ β V (q z.1 (-(z.2:ℤ))) →
        Exchange.Reads ν ψ e ξ τ β W (q z.1 (-(z.2:ℤ)+1)) →
      ∀ x : X, ‖x‖ ≤ 1 →
      ∀ {B n i : ℕ} {p : Site} {R r : Spacing} {F : Flow.Frame κ} {δ : ℝ}
        (h : Layout.Context K N z.2 B n p R ρ F b δ r) (hi : i ≤ n) (hp : ‖p‖ ≤ width m),
      (z.2:ℝ)^(4*N+8) ≤ (Layout.level F.ratio r i).val →
      (Layout.level F.ratio r i).val ≤ (width m:ℝ)^z.2 →
      ∀ {g₁ g₀ : Readout (A × Tag.Bits) ℝ m N z.2 ρ},
        let Q : TreeJet.Model (↥(Layout.domain m z.2) → A × Tag.Bits) :=
          TreeJet.table (U := U) (hbase z.1 (-(z.2:ℤ))) (Layout.domain m z.2) x
        Restore.Terminal.Exact (A := A × Tag.Bits) (m := m) (j := z.2) (K := K)
            (N := N) (n := n) (i := i) h hi hp Q lab (q z.1 (-(z.2:ℤ))) (q z.1 (-(z.2:ℤ)+1)) g₁ g₀ →
        (∀ a o, |g₁ a o| ≤ D) → (∀ a o, |g₀ a o| ≤ D) →
        ∃ f₁ f₀ : Readout (A × Tag.Bits) Direction m N z.2 ρ,
          Terminal (A := A × Tag.Bits) (m := m) (j := z.2) (K := K) (N := N)
            (n := n) (i := i) h hi hp Q lab U z.1 x k P ε χ D H A₀ σ g₁ g₀ f₁ f₀ := by
  obtain ⟨L₁,hL₁,n₁,_,M,hM,hpr⟩ := prices (q := q) (U := U) hν hf hζ ha hm hc hp hi hr hmark hbase hco hq
  obtain ⟨L₂,_,n₂,_,hsg⟩ := markers (A := A) hν hc hf hm hζ
  obtain ⟨σ,hσ,H,hH,G,hG,hrel,Z,hZ,hz,hchoose⟩ := choose ha hm hc β lab M k
  refine ⟨σ,hσ,H,hH,max L₁ L₂,hL₁.trans (le_max_left ..),?_⟩
  intro κ _ b ρ N D hD ε hε χ hχ hχ' A₀ P
  obtain ⟨t,w,a,hσ',hH',hcap,ht⟩ := hchoose ρ D ε hε χ hχ A₀ P
  have ha₀ := access (t := t) hp hc hr hi hv hshift w N
  have hy₁ := hpr k t.high t.positive
  have hy₀ := previous (f := fun s j u =>
    Priced ν ψ e ξ τ ζ β U (q s u) m L₁ n₁ k t.high M s j) hy₁
  have hn := thresholds hm N (max n₁ n₂) b.unit ρ
  filter_upwards [late_high.eventually ht,late_high.eventually hn,ha₀,hy₁,hy₀]
    with z hu hn' hacc hy hy' L hL V W he hV hW x hx B n i p R r F δ h hidx hpos
      hl hu' g₁ g₀ Q hg hg₁ hg₀
  obtain ⟨hterm,hproj,hlate⟩ := hu
  obtain ⟨hl₁,hl₂⟩ := max_le_iff.mp hL
  have hzone := h.plan.zone i hidx
  obtain ⟨hready,hsize⟩ := hn' hzone.short hzone.unit_le _ hl hu'
  have hw := row (x := x) (n₀ := max n₁ n₂) (P := V) (P' := W)
    (q₁ := q z.1 (-(z.2:ℤ))) (q₀ := q z.1 (-(z.2:ℤ)+1))
    hacc (hbase z.1 _) (hq z.1 _ _) hx hzone.positive hy hy' hL₁ hl₁
    (le_max_left n₁ n₂) hV hW (by
      intro hQ n' n'' hd h₁ h₂ u u' h₀ h₃
      exact hsg L hl₂ he hV hW hQ ((le_max_right ..).trans hd) h₁ h₂ h₀ h₃)
  rw [← hσ',← hH']
  exact deliver (x := x) (t := t) (w := w) (L := L) (U := U) (s := z.1)
    (g₁ := g₁) (g₀ := g₀) («lab» := lab) (n₀ := max n₁ n₂)
    (q₁ := q z.1 (-(z.2:ℤ))) (q₀ := q z.1 (-(z.2:ℤ)+1))
    h hidx hpos (hbase _ _) (hbase _ _) (hco _ _) (hco _ _) (hq _ _) (hq _ _)
    ha (zero_le_one.trans hM) hG hrel hmark hZ hz hcap hterm hproj hlate hw
    hready hsize hg hg₁ hg₀ hD hχ.le hχ'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
