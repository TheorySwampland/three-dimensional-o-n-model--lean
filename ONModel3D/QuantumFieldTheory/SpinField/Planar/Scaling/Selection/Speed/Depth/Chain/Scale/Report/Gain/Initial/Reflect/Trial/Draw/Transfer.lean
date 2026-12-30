module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Draw.Range

/-! Finite propagation under the complete sequence of updates.
Two trials can have different initial posteriors when the whole
observation window is sampled again. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t u m n : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

theorem stage_cone (hν : IsFreeBoundaryState betaChi ν) (h : Reported ν p P κ δ)
    (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ] (hu : u ≤ R)
    (hS : Stage u t S) (hw : move v (box m) ⊆ box R)
    {x y z a : Word A R} (hx : ∀ j ∈ move v (box m), Carrier.extend x j = Carrier.extend y j)
    (hz : z = a ∨ move v (box m) ⊆ box u)
    {F : Ω → ℝ} (hF : IsBoundedObservable F) (hp : Past L u S F) (hs : ConeRead L u t m v F) :
    (∫ σ, stageRatio P μ u t S x z σ * F σ ∂P.posterior ν R z) =
      ∫ σ, stageRatio P μ u t S y a σ * F σ ∂P.posterior ν R a := by
  induction S using Finset.strongInductionOn generalizing F with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · simp only [stageRatio_empty,one_mul]
      rcases hz with rfl | hwin
      · rfl
      have heq : F = fun _ => F (Stress.Fixed.exterior 0) :=
        funext fun σ => hs.start hp hwin σ _
      rw [heq,integral_const,integral_const,probReal_univ,probReal_univ]
    obtain ⟨i,hi,hprev,he,he'⟩ := hS.last hn hu
    have hiu := hS.1 hi
    have hiR := Critical.Cut.box_subset hu hiu
    have hs' : ConeRead L u t m v (cellMean P μ t (future R u t i) i x F) :=
      fun _ _ hστ => hs.cell h μ hiR hiu hw (fun _ _ => rfl) hστ
    have hm : cellMean P μ t (future R u t i) i x F =
        cellMean P μ t (future R u t i) i y F :=
      funext fun _ => hs.cell h μ hiR hiu hw hx (fun _ _ => rfl)
    rw [stage_erase hν h μ hu hi hiu he he' x z hF hp,
      stage_erase hν h μ hu hi hiu he he' y a hF hp,← hm]
    exact ih _ (erase_ssubset hi) hprev (cellMean_bounded h μ t _ i x hF)
      (hp.erase P μ x (self_future u t hiR) he') hs'

/-- A joint test localized to a window of coarse sites, including both
letters and the full spin contents of their cells. -/
def LocalRead (L b : ℕ) (v : Site) (F : Word A R → Ω → ℝ) : Prop :=
  ∀ x y σ τ, (∀ j ∈ move v (box b), Carrier.extend x j = Carrier.extend y j) →
    (∀ w, index 0 L w ∈ move v (box b) → σ w = τ w) → F x σ = F y τ

theorem draw_range (hν : IsFreeBoundaryState betaChi ν) (h : Reported ν p P κ δ)
    (hu : u ≤ R) (hw : move v (box m) ⊆ box R)
    {x y z a : Word A R} (hx : ∀ j ∈ move v (box m), Carrier.extend x j = Carrier.extend y j)
    (hz : z = a ∨ move v (box m) ⊆ box u)
    {b : ℕ} (hb : b + (t+1)^3*t ≤ m) {F : Word A R → Ω → ℝ}
    (hF : ∀ x, IsBoundedObservable (F x)) (hf : LocalRead L b v F) :
    (∫ σ, F x σ ∂draw ν p P u t x z) = ∫ σ, F y σ ∂draw ν p P u t y a := by
  have he : F x = F y := funext fun σ => hf _ _ _ _
    (fun j hj => hx j (cone_inside (cone_large (u := u) hb hj))) (fun _ _ => rfl)
  have hs : ConeRead L u t m v (F x) := fun σ τ hστ =>
    hf x x σ τ (fun _ _ => rfl) fun w hw' => hστ w (cone_large hb hw')
  rw [draw_integral h,draw_integral h,← he]
  exact stage_cone hν h _ hu (stage_full u t) hw hx hz (hF x) (Past.full _ _ _) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
