module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Cell

/-! Choose the depth before the layer price. The same physical window supports every later polynomial cutoff and all sufficiently accurate readings. -/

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


open Meet (PositiveScale)

variable {g : Filter ℕ} {w W₀ : ℕ → ℝ}

theorem dilated (hw : PositiveScale g w) (hJ : Depth.Common g w W₀) (C₁ D : ℕ) :
    ∀ᶠ i in g, C₁*Meet.depth w D i ≤ Meet.Weight.actual w W₀ i := by
  have hd := (Contact.room hw hJ.nonneg hJ.room).interior (2*(D+1)*C₁)
  filter_upwards [hd,Window.delayed hw D C₁] with i hi hu
  rw [mul_comm]
  exact (hu (Meet.depth w D i) (by omega)).trans hi

theorem arrange (F : Flow.Frame κ) (a : Fund ν b D₀ A₀ C b₀ B)
    (hw : PositiveScale g w) (hJ : Depth.Common g w W₀)
    (hC : 2 ≤ C₁) (hρ : 0 < (B:ℝ)^3*a.a.r) (hG : 0 ≤ G)
    (L : ℝ) (k M : ℕ) :
    ∀ᶠ b₁ in atTop, ∀ᶠ D in atTop, ∃ σ ∈ Set.Ioo (0:ℝ) 1,
      ∀ t : Budget a.u k 2 2 σ, ∀ d : ℕ, ∀ᶠ s in g,
        let j := Meet.depth w D s
        C₁*j ≤ Meet.Weight.actual w W₀ s ∧
        Reserve F a t C₁ j (C₁*j) d (2*Meet.depth w b₁ s) G L
          (Meet.window w s) (w s^(M+2)) := by
  filter_upwards [prices F hw (show 1 ≤ C₁ by omega) hρ a.decay hG L
    (Layout.precision a.u) k (M+2)] with b₁ hb₁
  filter_upwards [hb₁,eventually_ge_atTop 1] with D hd hD
  obtain ⟨σ,hσ,hp⟩ := hd
  refine ⟨σ,hσ,?_⟩
  intro t d
  filter_upwards [hp,dilated hw hJ C₁ D,
    (Whitney.Read.depth_top hw hD).eventually (reserved F a t hC d hσ)] with s hs ht hr
  exact ⟨ht,hr hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
