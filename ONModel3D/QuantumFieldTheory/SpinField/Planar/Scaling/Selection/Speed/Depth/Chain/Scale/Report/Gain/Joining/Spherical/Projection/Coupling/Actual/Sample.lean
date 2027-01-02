module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Sheet

/-! Construct a single bounded sample from the printed column and
its actual dual. The auxiliary entry bound is replaced by the bound at the
frozen inverse before any registration model is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Actual

open Network Network.Flow
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Calibration.Parent.Seed
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Critical
open Critical.Interaction (UnitTwoPoint Kernel)
open Filter
open scoped Classical Topology Ring

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η μ : Wide} {X : Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {I : Type*} {f : Filter I}
    {x : I → Table.Map t.frame.Tone}
    {K : I → Kernel 2} {δ : I → ℝ}

def Printed (μ : Wide) (x : Table.Map t.frame.Tone) (K : Kernel 2) (δ : ℝ) :=
  ∃ U : Module.End ℝ (κ → ℝ), (∀ y, Mark.gram t.frame (Grade.law K δ) (U y) = y) ∧
    t.book.Printed (Grade.law K δ) U t.frame (t.gain.actual μ x)

theorem samples (hw : μ.val ≤ η.val)
    (hx : Tendsto x f (𝓝 (t.frame.slice t.gain.sheet μ.width)))
    (hd : Tendsto δ f (𝓝 Δ))
    (hi : ∀ᶠ i in f, Spherical.Moment.Exchangeable (K i) ∧
      Critical.Interaction.Conformal (K i) (δ i) ∧
      ∀ n l, ContinuousOn (K i n l) {x | Function.Injective x})
    (hp : ∀ᶠ i in f, Printed t μ (x i) (K i) (δ i)) :
    ∃ C > (0:ℝ), ∀ᶠ i in f,
      ∃ p : Grade.Raw t.gain t.book μ C (bound X) Δ,
        p.K = K i ∧ p.δ = δ i ∧ p.x = x i ∧
        Coupling.Raw.Record X p (localTable t J μ (x i)) ∧
        p.D = (Orbit.inverse X (localTable t J μ (x i))).toLinearMap := by
  obtain ⟨C,hC,hv⟩ := t.gain.uniform hx
  have hz := local_tendsto t J hw hx
  have hδ := hd.eventually (Icc_mem_nhds (sub_lt_self Δ one_pos) (lt_add_one Δ))
  refine ⟨C,hC,?_⟩
  filter_upwards [hi,hp,hv,hδ,hz.eventually (entry t X),hz.eventually (Unroll.inverse X)]
    with i h₀ h₁ h₂ h₃ h₄ h₅
  obtain ⟨U,hU,hY⟩ := h₁
  let q : Grade.Raw t.gain t.book μ C ‖LinearMap.toContinuousLinearMap U‖ Δ :=
    ⟨K i,δ i,h₀.1,h₀.2.1,h₀.2.2,h₃,U,hU,Orbit.entry_bound (LinearMap.toContinuousLinearMap U),x i,hY,h₂⟩
  have hr : Coupling.Raw.Record X q (localTable t J μ (x i)) :=
    Coupling.Raw.transport J t.result.solution.steady hw t.book_ends q
  let p : Grade.Raw t.gain t.book μ C (bound X) Δ :=
    ⟨K i,δ i,h₀.1,h₀.2.1,h₀.2.2,h₃,U,hU,h₄ q hr,x i,hY,h₂⟩
  exact ⟨p,rfl,rfl,rfl,Coupling.Raw.transport J t.result.solution.steady hw t.book_ends p,
    (LinearMap.ext fun y => h₅ hr.stamp y).symm⟩

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
