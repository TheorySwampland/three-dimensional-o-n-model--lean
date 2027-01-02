module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Tail

/-! Use the same exponential test box for every outer mark and every individual divisor. This estimate needs only a linear bound for each real inverse reference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

open Filter Finset MeasureTheory NonGaussian Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Critical
open Meet (window PositiveScale)
open Meet.Reading (positive Hilbert)
open Recovery.Layer.Band.Tree (combine le_combine)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Selection.Letter.Packet.Field (Model)
open Actual.Ancestor
open Actual.Ancestor.Shift.Scale (radius)
open Actual.Ancestor.Coordinate.Center (Native)
open Actual.Jet (Fields Laws)
open Real (exp)
open scoped Classical RealInnerProductSpace Topology

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w α : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S j : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {I : Type} [Fintype I] {p : Potential.Profile v g w Z D hκ r f S χ}
    {B : OrthonormalBasis I ℝ X}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open WordJet (testNorm Direction)
open PowerSeries (coeff C)
open Potential
open Actual.Ancestor.Insert (before after)
open Reverse (Test)


open Shift.Scale (Bounded factor)
open Network
variable [FiniteDimensional ℝ X] {ρ : Type} (F : Flow.Frame ρ)
    (z : ℝ) (a : Fin 2 → A → ℝ) (ha : ∀ i x, |a i x| ≤ 1)
    {J : ℕ → ℝ}
local notation "t₀" => fun s => move (-(j s:ℤ)) s
local notation "y₀" => cellScale j

def Floors (g : Filter ℕ) (Z : ℕ → Letters A) (mark : Fin 2 → A → ℝ) : Prop :=
  ∃ d₀ : ℕ, ∃ M ≥ (0:ℝ), ∀ᶠ t in g, ∀ d ≥ d₀, RealLeg (Z t) mark d (M*d)

theorem fee_volume (hj : Tendsto j l atTop) (k b : ℕ) {C M : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) :
    ∃ L : ℕ, ∀ᶠ s in l, ∀ i, ∀ e ≤ length F,
      |volume F i (j s)| * (|z| ^ e *
        (fee k (z^2*factor y₀ C s) (M*radius y₀ b s))^e) ≤ exp ((L:ℝ)*j s) := by
  have hy := cell_positive hj
  have hf := fee_bounded hy
    ((Shift.Scale.constant hy (sq_nonneg z)).mul (Shift.Scale.positive l y₀ hC))
    ((Shift.Scale.constant hy hM).mul (Shift.Scale.bounded_radius hy b)) k
  have h₁ := Shift.Scale.constant hy zero_le_one
  have h₂ := (h₁.add (Shift.Scale.constant hy (abs_nonneg z)) hy).pow (length F)
  obtain ⟨T,hT,he⟩ := ((period_bounded F hj).pow 3).mul
    (h₂.mul ((h₁.add hf hy).pow (length F)))
  refine ⟨⌈T⌉₊,?_⟩
  filter_upwards [he,hy.large] with s hs ht i e he'
  let u := fee k (z^2*factor y₀ C s) (M*radius y₀ b s)
  have hu : 0 ≤ u := fee_nonneg _ (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    (mul_nonneg hM (Nat.cast_nonneg _))
  have hp (r : ℝ) (hr : 0 ≤ r) : r^e ≤ (1+r)^(length F) :=
    (pow_le_pow_left₀ hr (le_add_of_nonneg_left zero_le_one) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right hr) he')
  refine le_trans ?_ (hs.2.trans (Real.exp_le_exp.mpr (mul_le_mul (Nat.le_ceil _)
    (by rw [cell_log]; exact sub_le_self _ zero_le_one) (zero_le_one.trans ht) (Nat.cast_nonneg _))))
  exact mul_le_mul (volume_upper F i _) (mul_le_mul (hp _ (abs_nonneg _)) (hp u hu)
    (pow_nonneg hu _) (by positivity)) (mul_nonneg (by positivity) (pow_nonneg hu _))
      (pow_nonneg (pow_pos F.period_pos _).le _)

include ha in
set_option maxHeartbeats 2200000 in
theorem reference_bound (hw : Horizon.Wide g l w J y₀ p.R S)
    (hreal : Floors g Z (scaled z a)) (k : ℕ) :
    ∃ b L : ℕ, ∀ᶠ s in l, ∀ i : ℕ, 4*i ≤ j s → ∀ u,
      let n := radius y₀ b s
      (j s+1)^2 ≤ n ∧ n ≤ ⌈exp ((b:ℝ)*j s)⌉₊ ∧
      sites (j s+1) (marks F i (j s) u) ⊆ box n ∧
      ∀ x, ‖x‖ ≤ 1 →
      |volume F i (j s)| * testNorm k 1 (normalized p z a (marks F i (j s) u) ((t₀) s) x) ≤
        exp ((L:ℝ)*j s) := by
  obtain ⟨d₀,V,hV,hreal⟩ := hreal
  obtain ⟨ht,hr⟩ := cell_position hw
  have hj := cell_top hw
  obtain ⟨b,hb⟩ := covers F hj d₀
  obtain ⟨r₁,_,hp⟩ := Insert.paid (Insert.along_series p.series ht) hw.active hr k
  obtain ⟨M,hM,hroom⟩ := Advance.Forward.room hw.active b m 1
  obtain ⟨C,hC,hp⟩ := hp M hM
  obtain ⟨L,he⟩ := fee_volume F z hj k b hC hV
  refine ⟨b,L,?_⟩
  filter_upwards [hb,he,hp,hroom,p.supply ht hw.active hr b,ht.eventually hreal,
    ht.eventually p.geometry.positions,ht.eventually (shows p k)]
    with s hb₀ hpay hp₀ hroom₀ hs hr₀ ht₀ hd i hi u
  intro n
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hb₀ i hi
  refine ⟨h₁,h₂,h₅ u,fun x hx => ?_⟩
  have hc := ((hroom₀ n le_rfl).2.1.trans (Nat.div_le_self _ 4)).trans (le_combine _ m)
  have hmeas : Insert.Measured hκ p.lower p.F ((t₀) s) x (p.R ((t₀) s)) hs k r₁ (factor y₀ C s) :=
    hp₀ x hx hs hc (p.R ((t₀) s)) le_rfl (Nat.le_succ _)
  have hq : p.q ((t₀) s) (p.R ((t₀) s)) = Z ((t₀) s) := congrArg Z ht₀
  refine le_trans (mul_le_mul_of_nonneg_left (marked_bound (p := p) z a ha
    hq hd x hs hmeas (marks F i (j s) u) ?_) (abs_nonneg _))
    (hpay i _ (length_bound F i _ u))
  intro v
  dsimp only
  rw [(support_marks F i _ u v).2]
  have hu := hr₀ _ h₃
  exact ⟨h₄,hu.1,hu.2.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₄) hV)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
