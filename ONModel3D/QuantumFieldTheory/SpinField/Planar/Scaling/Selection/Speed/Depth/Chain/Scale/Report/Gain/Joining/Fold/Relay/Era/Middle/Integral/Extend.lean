module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reserve

/-! Fix the geometric tail budget independently of the sensor precision. Reuse the same measurement for every longer admissible arm. -/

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

variable {ρ χ : ℝ} {m₀ : ℕ}

theorem Priced.extend (h : Priced F ρ χ G L W σ E j J k m)
    (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1)
    (hpaid : 2*exp (-1*j) + exp (overhead F G L * W)*ρ^m₀ ≤ E)
    (hm : m₀ ≤ n) (hn : (n:ℝ) ≤ Lag.Band.span F*j) :
    Priced F ρ χ G L W σ E j J k n := by
  refine ⟨h.unit,h.room,h.extent,h.positive,h.original,h.dilated,h.small,h.growth,h.column,
    hn,h.offset,?_⟩
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one h₀ h₁ hm) (Real.exp_pos _).le)) hpaid

theorem Reserve.lengthen (F : Flow.Frame κ) (a : Fund ν b D₀ A₀ C b₀ B)
    (t : Budget a.u k l 2 σ) (hC : 2 ≤ C₁) (d : ℕ) (hσ : σ ∈ Set.Ioo (0:ℝ) 1)
    (h₀ : 0 < (B:ℝ)^3*a.a.r) :
    ∀ᶠ j in atTop, ∀ {m m₀ : ℕ} {G L W E : ℝ},
      Reserve F a t C₁ j (C₁*j) d m G L W E →
      2*exp (-1*j) + exp (overhead F G L * W)*((B:ℝ)^3*a.a.r)^m₀ ≤ E →
      ∀ n ≥ m₀,
        (n:ℝ) ≤ Lag.Band.span F*j → Reserve F a t C₁ j (C₁*j) d n G L W E := by
  filter_upwards [reserved F a t hC d hσ] with j hj
  intro m m₀ G L W E h hpaid n hm hn
  exact hj (h.price.extend h₀.le a.decay.le hpaid hm hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
