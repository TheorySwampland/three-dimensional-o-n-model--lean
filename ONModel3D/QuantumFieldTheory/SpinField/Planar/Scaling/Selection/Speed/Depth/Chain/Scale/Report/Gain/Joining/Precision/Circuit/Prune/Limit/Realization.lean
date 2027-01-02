module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Limit.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Limit.Weak.Second

/-! A single square-integrable field represents the signed polynomial against all fixed square-integrable tests along one sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer

open Critical Reference MeasureTheory Filter Finset
open Network.Flow
open Network.Flow.Mark (Leg token)
open QFTInfra.Foundation (Point radius)
open Critical.Interaction (Kernel)
open Chain.Scale.Report.Gain.Joining
open Recovery.Letter
open Recovery.Strong.Magnetic (info info_mono)
open Letter.Packet.Field.Annulus (band)
open Spherical (Hall Data)
open scoped Topology Classical RealInnerProductSpace

variable {μ : FieldLaw 2} {δ c ℓ R : ℝ} {K : Kernel 2} {G : Reference.Source}
    {A : Type} [Fintype A] {V : Reader (A × Tag.Bits)} {ψ : RealTest}
    {n : ℕ} {w : Fin n → Leg} {a : Spacing} {p : Point 2}
    {f g : Leg → Prop} {X Y : Mark.Space ℝ} {U : Set (Point 2)}
local notation "μ₀" => μ.toMeasure

variable {J : ℕ → ℕ} {Z H : Field 2 → ℝ}

structure Realization (μ : FieldLaw 2) (V : Reader (A × Tag.Bits)) (δ ℓ c : ℝ)
    (X : Mark.Space ℝ) (J : ℕ → ℕ) (Z : Field 2 → ℝ) : Prop where
  square : MemLp Z 2 μ.toMeasure
  increasing : StrictMono J
  limit : ∀ H : Field 2 → ℝ, MemLp H 2 μ.toMeasure →
    Tendsto (fun k => ∫ ω, H ω * eval μ V δ ℓ c (J k) X ω ∂μ.toMeasure)
      atTop (𝓝 (∫ ω, H ω * Z ω ∂μ.toMeasure))

theorem Sample.realize (h : Sample μ V δ ℓ K ψ) (hc : 0 < c)
    (hx : X ∈ pieces c f) :
    ∃ J Z, Realization μ V δ ℓ c X J Z := by
  obtain ⟨B,_,hh⟩ := h.polynomial_bound hc hx
  obtain ⟨Z,hZ,J,hj,hb⟩ := weak_subsequence (μ := μ₀)
    (X := fun k => eval μ V δ ℓ c k X)
    (fun k => (eval_capped μ V δ ℓ c k X).mem)
    ⟨B^2,sq_nonneg B,hh.mono fun _ hk => hk.2⟩
  refine ⟨J,Z,hZ,hj,fun H hH => ?_⟩
  simpa only [mul_comm] using hb H hH

theorem Realization.estimate (h : Realization μ V δ ℓ c X J Z)
    (hH : MemLp H 2 μ₀) {B : ℝ}
    (hb : ∀ᶠ k in atTop, |∫ ω, H ω * eval μ V δ ℓ c k X ω ∂μ₀| ≤ B) :
    |∫ ω, H ω * Z ω ∂μ₀| ≤ B :=
  le_of_tendsto (h.limit H hH).abs (h.increasing.tendsto_atTop.eventually hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer
end
