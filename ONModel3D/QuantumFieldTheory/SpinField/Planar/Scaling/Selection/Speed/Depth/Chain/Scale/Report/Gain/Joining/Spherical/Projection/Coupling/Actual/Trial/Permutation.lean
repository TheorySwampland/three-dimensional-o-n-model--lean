module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.CoefficientRead
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Raw.Clip

/-! A permutation of the same physical inventory preserves the marked count,
the gap integral and every coefficient of the pressure surface. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Actual


open Network Network.Flow
open Registration
open Shield.Frontier.Letter.Activation.Record.Arc
open Pressure.Convolution (inventory reorder_of_inventory)
open scoped Classical

theorem price_inventory {κ : Type} {F : Frame κ} (M : Model F)
    (s : ℝ) (θ : Wide) {g h : Mixed.Graph} (he : inventory g = inventory h) :
    Surface.price M s θ g = Surface.price M s θ h := by
  obtain ⟨b,hb⟩ := reorder_of_inventory he
  have hw : ∀ i, g.word.2 i = h.word.2 (b i) := fun i => congrArg Prod.fst (hb i)
  have hp : ∀ i, g.pole i = h.pole (b i) := fun i => congrArg Prod.snd (hb i)
  have hn : g.word.1 = h.word.1 := by simpa only [Fintype.card_fin] using Fintype.card_congr b
  have hi : count g.word.2 = count h.word.2 := by
    unfold count
    rw [← Equiv.sum_comp b]
    simp only [hw]
  have hd : Atlas.Gap.density g.point g.initialScale = Atlas.Gap.density h.point h.initialScale := by
    funext r
    have hc : Atlas.Gap.cover g.point g.initialScale r =
        Atlas.Gap.cover h.point h.initialScale r := by
      ext z
      simp only [Atlas.Gap.cover,Set.mem_iUnion,Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i,hi⟩
        exact ⟨b i,by simpa only [Mixed.Graph.initialScale,Mixed.Graph.point,hw,hp] using hi⟩
      rintro ⟨j,hj⟩
      obtain ⟨i,rfl⟩ := b.surjective j
      exact ⟨i,by simpa only [Mixed.Graph.initialScale,Mixed.Graph.point,hw,hp] using hj⟩
    rw [Atlas.Gap.density,Atlas.Gap.density,Atlas.Gap.mass,Atlas.Gap.mass,hc]
  have hg : g.gap s = h.gap s := by
    rw [Mixed.Graph.gap,Mixed.Graph.gap,Atlas.Gap.total,Atlas.Gap.total,hd]
  simp only [Surface.price,Surface.size,Model.extent,hn,hi,hg]

open Network Network.Flow
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Critical
open Critical.Interaction (Kernel)
open Equator.Rigid (normalizedKernel)
open Stress.Fusion.Odd (Full)
open Network.Volume (unitVolume)
open Filter
open Registration
open scoped Classical Topology Ring

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ P d u : ℝ} [FiniteDimensional ℝ (low Q Δ 3)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η : Wide} {X : Supply κ Q Δ 3 d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)
    {kit : Atlas.Column.Kit X.F u Δ η} (c : Atlas.Column.Selected X kit)
    {I : Type} (f : Filter I) (L₀ : I → Kernel 2) (δ₀ : I → ℝ)

set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 3500000
set_option maxRecDepth 6144


open Calibration.Parent.Seed
open Shield.Frontier.Letter.Activation.Record.Arc
open Atlas (Cell)
open Acceleration.Start
variable {t J c f L₀ δ₀} (a : Window t J c f L₀ δ₀)

variable {R : ℝ} (γ : ℝ → I)
    (E₁ : Surface.Extension.Input t.gain a.μ (a.x ∘ γ) (a.dual ∘ γ) (δ₀ ∘ γ) Δ R)
    (M : Model t.frame) (n : ℕ)

variable {a γ E₁ M n} (w : Values a γ E₁ M n)

variable {θ : Wide}
local notation "W" => Surface.State (Cell n) Unit M n
local notation "D" => (1/(n:ℝ))

theorem Values.permute (ht : Tendsto γ (𝓝 0) f) (hθ : M.loss ≤ θ.val)
    (hm : M.radius*D ≤ 1) (j : ℕ) (v v' : W) (he : inventory v.2.val = inventory v'.2.val) :
    coeff 0 (w.T θ) j v = coeff 0 (w.T θ) j v' := by
  rw [← one_mul (coeff 0 (w.T θ) j v')]
  refine w.transfer ht hθ j v v' 1 (price_inventory M D θ he.symm) ?_
  intro x b _
  obtain ⟨b₁,hb⟩ := reorder_of_inventory he
  rw [one_mul]
  exact Mixed.Magnetic.Raw.globalAt_perm b₁ (fun i => congrArg Prod.fst (hb i))
    (fun i => congrArg Prod.snd (hb i)) b t.result.valid.fit v.2.property hm

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
