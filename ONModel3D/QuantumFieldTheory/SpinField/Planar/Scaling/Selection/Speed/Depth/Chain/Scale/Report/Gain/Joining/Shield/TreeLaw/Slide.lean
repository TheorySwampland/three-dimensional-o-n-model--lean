module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Crop

/-! The real finite sample projects both to a fixed prefix and to the
priced tree. Both projections commute with full restoration of the
private channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Experiment.Layout m}
    {A P S : Finset L.Index} {r r' : Experiment.Rows L B}
    {t : Balance.Track B ρ J b G}

open Experiment (PricesAt)
open Real (exp)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Z : Finset Site}
    {k : ℕ} {p : PricesAt B m Z} {D : Finset ↥Z} {χ δ C : ℝ}
    {hν : IsFreeBoundaryState betaChi ν}

attribute [local instance 2000] indexDecidable stopDecidable
attribute [local instance] initialProbability priceProbability

open LayerBridge.Exterior (read)

namespace TreeLaw

variable {η : Pattern 2 L.region}

open Physical.Window (region bridge shortRows Projects)
variable {Λ : Finset Site} {j : ℕ}

variable {v : Experiment.Rows ((region L Λ).grow (k+1)) B}
    {p₀ : Experiment.Rows (region L Λ) B}
    {w : Experiment.Rows (region (L.grow (j+1)) Λ) B}

theorem slide (t : Balance.Track B ρ J b G)
    (hl : L.Separate) (hk : j < k)
    (ho : Projects ρ ((region L Λ).embedding k) p₀ v)
    (hs : Projects ρ (bridge L Λ hk) w v)
    (f : (L.Index → B) → ℝ) :
    Window.draw ν t w ((f ∘ crop L j) ∘ extract (L := region (L.grow (j+1)) Λ) b) =
      Window.draw ν t p₀ (f ∘ extract (L := region L Λ) b) := by
  have hr := (region L Λ).grow_separate (Window.separate L Λ hl) (k+1)
  let g := (f ∘ extract (L := region L Λ) b) ∘ ((region L Λ).embedding k).project b
  refine (hs.draw_eq hr t g _ (fun x => ?_)).symm.trans (ho.draw_eq hr t g _ (fun _ => rfl))
  exact congrArg f (crop_project L Λ hk b x).symm

theorem project_both (t : Balance.Track B ρ J b G)
    (hl : L.Separate) (hk : j < k)
    (ho : Projects ρ ((region L Λ).embedding k) p₀ v)
    (hu : Unpriced ρ v k)
    (f : (L.Index → B) → ℝ) :
    let w := shortRows L Λ j k v ρ.kernel
    let g := (f ∘ crop L j) ∘ extract (L := region (L.grow (j+1)) Λ) b
    let g' := f ∘ extract (L := region L Λ) b
    Window.draw ν t w g = Window.draw ν t p₀ g' ∧
      Window.draw ν t (restore w ∅ ρ.kernel) g =
        Window.draw ν t (restore p₀ ∅ ρ.kernel) g' := by
  have hh : Projects ρ (bridge L Λ hk) (shortRows L Λ j k v ρ.kernel) v :=
    Window.project _ _ hu (by omega)
  exact ⟨slide t hl hk ho hh f,
    slide t hl hk (ho.restored hu le_rfl) (hh.restored hu (by omega)) f⟩

end TreeLaw

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
