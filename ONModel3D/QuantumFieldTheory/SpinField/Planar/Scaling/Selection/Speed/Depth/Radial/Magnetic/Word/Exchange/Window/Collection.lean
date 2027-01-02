module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Window.Overflow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Window.Panel
import Mathlib.Tactic.Linarith

/-! Choose one threshold for the original scalar, both forms of clipping error and the geometrical separation of the same word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Window

open Critical Filter Finset Real MeasureTheory NonGaussian Stress TreeJet WordJet PowerSeries
open Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Network
open Network.Flow.Mark (Book)
open Contact (Words marks)
open Magnetic.Word.Geometry (Ready)
open Meet.Mixing (mean)
open Meet.Weight (start)
open Survey (Index thickness shell)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m G B k s j : ℕ} {ψ : RealTest} {e : Tag.Gain} {freq τ ζ α : ℝ}
    {K : Channel (width m) (A × Tag.Bits)} {β : Group3 →* Equiv.Perm A}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)} {l : Filter ℕ} {N : ℕ → ℕ}
    {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ} {b : Book κ}
    {P : ℕ → ℝ} {R ρ : Spacing}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ (A × Tag.Bits) X}
    {C₀ C₁ C₂ b₁ L b₂ c H : ℝ} {M : ℕ → F.Tone → ℝ}
local notation "Y" => fun j => shell m G (thickness 4 j)
local notation "mark" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x
local notation "p₀" => Profile.sample (fun i => Survey.panel K ((Y) i) mark) U

omit [Fintype κ] [DecidableEq κ] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem records (hc : Meet.Mixing.Interior K) (hr : Adjust.Geometry F b m G 1 B R ρ α) :
    ∃ D ≥ (1:ℝ), ∀ t : F.Tone, ∀ j ≥ Meet.Weight.start D (F.size t),
      ∀ w, Ready α t j w → Expense.Record K G j (marks b t j w) := by
  have hgα : 16 ≤ (G:ℝ)*α := by
    linarith only [hr.gap,mul_le_mul_of_nonneg_left hr.spread (Nat.cast_nonneg (α := ℝ) G)]
  exact Expense.record b hr.width_eq hc hr.short hr.margin.positive.le
    (lt_of_lt_of_le (by decide) hr.index) hgα

set_option maxHeartbeats 1800000 in
theorem collection (hc : Meet.Mixing.Interior K) (hr : Adjust.Geometry F b m G 1 B R ρ α)
    (hcons : ∀ s n, Consistent U s n)
    (he : ∀ s n S, Profile.base ∘ Profile.test U s n (S := S) = mean (q s n) S)
    (hex : Contact.Expenses K Y mark q U l F b P N α C₁)
    (hend : Contact.Endpoints K Y mark q l F b P N M α C₂ b₁ L b₂)
    (ho : Contact.Overflow K Y mark q l F b P N α C₀ H c) (h₁ : 1 ≤ b₁)
    (h₀ : 0 < c) (a : Cost.Rate k) :
    ∃ D ≥ (1:ℝ), ∀ᶠ s in l, ∀ t : F.Tone, F.size t ≤ P s →
      ∀ j ∈ Icc (Meet.Weight.start D (F.size t)) (N s),
      ∀ x : X, ‖x‖ ≤ 1 → ∀ w, Ready α t j w →
      Panel K G j mark (marks b t j w) U s (-(j:ℤ)) x (q s (-(j:ℤ)))
        a H (Leaf.charge c) (2*b₁) := by
  obtain ⟨D₀,hD,h₀'⟩ := records hc hr
  obtain ⟨D₁,_,h₁'⟩ := hex.trimmed hend ho h₁ h₀ he k a.low_pos (Wedge.tolerance_pos k)
  obtain ⟨D₂,_,h₂⟩ := hex.isolated hend ho h₁ h₀ he k a.low_pos (Wedge.tolerance_pos k)
  obtain ⟨D₃,_,h₃⟩ := hex.normalizers hcons k a.positive
  let D := max (max D₀ D₁) (max D₂ D₃)
  refine ⟨D,hD.trans ((le_max_left ..).trans (le_max_left ..)),?_⟩
  filter_upwards [h₁',h₂,h₃] with s hs ht hu t hv j hj x hx w hw
  obtain ⟨hl,hr'⟩ := mem_Icc.mp hj
  have hd {d : ℝ} (h : d ≤ D) : j ∈ Icc (Meet.Weight.start d (F.size t)) (N s) :=
    mem_Icc.mpr ⟨(Layer.later (F.size_nonneg t) h).trans hl,hr'⟩
  have hh : D₀ ≤ D := (le_max_left ..).trans (le_max_left ..)
  exact ⟨h₀' t j (mem_Icc.mp (hd hh)).1 w hw,hcons s (-(j:ℤ)),he s (-(j:ℤ)) _,
    hs t hv j (hd ((le_max_right ..).trans (le_max_left ..))) x hx w hw,
    ht t hv j (hd ((le_max_left ..).trans (le_max_right ..))) x hx w hw,
    hu t hv j (hd ((le_max_right ..).trans (le_max_right ..))) x hx w hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Window
end
