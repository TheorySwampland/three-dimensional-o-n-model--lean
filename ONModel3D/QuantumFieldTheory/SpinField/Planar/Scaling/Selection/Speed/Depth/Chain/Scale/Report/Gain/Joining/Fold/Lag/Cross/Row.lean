module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Compatible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Axis.Conclusion

/-! At each live physical scale keep the separate fine measurements and a single sum over the complete parent cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross

open Critical Filter Finset Reference Network PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow.Mark (Book)
open TreeJet (late table Baseline Consistent late_high late_stage)
open Relay
open Real (exp)
open scoped Classical Topology

variable {A X κ : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K N j m B i n s k : ℕ} {F : Flow.Frame κ} {b : Book κ} {Q : Channel (width m) A}
    {p : Site} {R ρ r : Spacing} {ε M : ℝ}
    {U : ℤ → Expansion ℕ A X} {l : Filter ℕ} {T : ℕ → ℕ}
    {lab : Fin 2 → A → ℝ} {x y : X}
    {W : ∀ (_ : ℕ) (j : ℕ), X → X → Recovery.Letter.Word A (j^2) → Direction}
    {Y : ℕ → X → X → Band.Field κ}

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

def FineRow (Q : Channel (width m) A) (F : Flow.Frame κ) (b : Book κ)
    (lab : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (W : ∀ (_ : ℕ) (j : ℕ), X → X → Recovery.Letter.Word A (j^2) → Direction)
    (Y : ℕ → X → X → Band.Field κ) (K N k s j : ℕ) : Prop :=
  ∀ hU : Baseline U s (-(j:ℤ)), ∀ x : X, ‖x‖ ≤ 1 → ∀ y : X, ‖y‖ ≤ 1 →
  ∀ d, Band.Live F K j d →
  ∀ {B : ℕ}, F.ratio.val = B → ∀ {n i : ℕ} {R ρ r : Spacing} {ε : ℝ},
  ∀ (_h₀ : Layout.Context Q N j B n 0 R ρ F b ε r)
    {p : Site} (h : Layout.Context Q N j B n p R ρ F b ε r)
    (hi : i ≤ n) (hp : ‖p‖ ≤ width m), Layout.level F.ratio r i = Axis.scale F d j →
    ∀ (z : κ) (o : ℕ), o ≤ k →
    |Y s x y j d z o - Record.amount h hi hp
      (table hU (Layout.domain m j) x) lab U s x (W s j x y) z true o| ≤ exp (-1*j)

def ParentRow (Q : Channel (width m) A) (F : Flow.Frame κ) (b : Book κ)
    (lab : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (W : ∀ (_ : ℕ) (j : ℕ), X → X → Recovery.Letter.Word A (j^2) → Direction)
    (Y : ℕ → X → X → Band.Field κ) (K N k s j : ℕ) : Prop :=
  ∀ hU : Baseline U s (-(j:ℤ)), ∀ x : X, ‖x‖ ≤ 1 → ∀ y : X, ‖y‖ ≤ 1 →
  ∀ d, Band.Live F K j d →
  ∀ {B : ℕ}, F.ratio.val = B → ∀ {n i : ℕ} {R ρ r : Spacing} {ε : ℝ},
  ∀ (H : ∀ u : ↥(box m), Layout.Context Q N j B n u.val R ρ F b ε r)
    (hi : i ≤ n) (hp : ∀ u : ↥(box m), ‖u.val‖ ≤ width m),
    Layout.level F.ratio r i = Axis.scale F d j →
    ∀ (z : κ) (o : ℕ), o ≤ k →
    |(∑ u : ↥(box m), Record.amount (H u) hi (hp u)
        (table hU (Layout.domain m j) x) lab U s x (W s j x y) z false o) -
      Fintype.card (↥(box m)) * Y s x y (j-1) d z o| ≤ Fintype.card (↥(box m)) * exp (-1*j)

theorem paired
    (hf : ∀ k K N : ℕ, 1 ≤ K → 1 ≤ N → ∀ᶠ z : ℕ × ℕ in late l T,
      FineRow Q F b lab U W Y K N k z.1 z.2)
    (hp : ∀ k K N : ℕ, 1 ≤ K → 1 ≤ N → ∀ᶠ z : ℕ × ℕ in late l T,
      ParentRow Q F b lab U W Y K N k z.1 z.2) :
    Paired l T Q F b lab U W Y := by
  intro k K N hK hN
  filter_upwards [hf k K N hK hN,hp k K N hK hN,late_high.eventually_ge_atTop 1]
    with z h₁ h₂ hj hU x hx y hy i n hc B hB R ρ ε H hu
  let c : ↥(box m) := ⟨0,mem_box_norm.mpr (by rw [norm_zero]; exact Nat.cast_nonneg _)⟩
  apply compatible hj
  intro q a o ho
  have hd := hc.active q
  have he := Band.level_eq F i z.2 n q
  have hi := Nat.le_of_lt_succ q.isLt
  exact ⟨fun u => h₁ hU x hx y hy _ hd hB (H c) (H u) hi (hu u) he a o ho,
    h₂ hU x hx y hy _ hd hB H hi hu he a o ho⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross
end
