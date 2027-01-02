module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Segment

/-! Choose the required replacement accuracy and the common sensor budget independently of the observed point and all its active cuts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

open Critical Filter Network MeasureTheory
open Network.Flow.Mark (Book)
open Relay.Clock (Fund Budget)
open Relay.Record (ticket)
open Real (exp log)
open scoped Topology

variable {κ : Type} [Fintype κ] {b : Book κ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {D₀ A₀ C b₀ σ : ℝ} {B j k l d : ℕ}
    {a : Fund ν b D₀ A₀ C b₀ B} {t : Budget a.u k l 2 σ}


variable {C₁ J n m M₁ M₂ : ℕ} {F : Flow.Frame κ} {v : ℤ} {G L W E : ℝ}

def demand (F : Flow.Frame κ) (B C₁ M₂ : ℕ) :=
  ⌈max (3*log F.period+1) (request C₁ M₂ B)⌉₊

omit [Fintype κ] in
theorem demand_high (F : Flow.Frame κ) (B C₁ M₂ : ℕ) :
    3*log F.period+1 ≤ demand F B C₁ M₂ :=
  (le_max_left _ _).trans (Nat.le_ceil _)

omit [Fintype κ] in
theorem demand_limb (F : Flow.Frame κ) (B C₁ M₂ : ℕ) :
    request C₁ M₂ B ≤ demand F B C₁ M₂ :=
  (le_max_right _ _).trans (Nat.le_ceil _)

structure Reserve (F : Flow.Frame κ) (a : Fund ν b D₀ A₀ C b₀ B) (t : Budget a.u k l 2 σ)
    (C₁ j J d m : ℕ) (G L W E : ℝ) : Prop where
  length : J = C₁*j
  large : 7 ≤ J
  original : j ≤ J
  price : Priced F ((B:ℝ)^3*a.a.r) (Layout.precision a.u) G L W σ E j J k m
  fund : Funded (ticket (a := a) t) d B J σ
  mass : limitPrice (ticket (a := a) t) ≤ exp J
  card : 20*(Fintype.card κ:ℝ) ≤ exp j
  period : σ ∈ Set.Ioo (0:ℝ) 1
  descent : ∀ v : ℤ, (v.natAbs:ℝ) ≤ L*W → Nonempty (Segment F d j J m v)

theorem reserved (F : Flow.Frame κ) (a : Fund ν b D₀ A₀ C b₀ B) (t : Budget a.u k l 2 σ)
    (hC : 2 ≤ C₁) (d : ℕ) (hσ : σ ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ j in atTop, ∀ {m : ℕ} {G L W E : ℝ},
      Priced F ((B:ℝ)^3*a.a.r) (Layout.precision a.u) G L W σ E j (C₁*j) k m →
      Reserve F a t C₁ j (C₁*j) d m G L W E := by
  have ht : Tendsto (fun j => C₁*j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left j (by omega : 0 < C₁)) tendsto_id
  filter_upwards [ht.eventually_ge_atTop 7,ht.eventually (funded (a := a) t hσ.1 d),
    ht.eventually (late_mass (a := a) t),large_card κ,segments F d hC] with j hj hf hb hc hs
  intro m G L W E hp
  exact ⟨rfl,hj,Nat.le_mul_of_pos_left _ (by omega),hp,hf,hb,hc,hσ,fun _ hv => hs hp hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
