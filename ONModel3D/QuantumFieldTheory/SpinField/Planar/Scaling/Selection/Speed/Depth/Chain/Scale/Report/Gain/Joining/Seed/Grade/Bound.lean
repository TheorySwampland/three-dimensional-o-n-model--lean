module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Grade.Average

/-! A single comparison of mixed-grade tests bounds both the first
price and the terminal hit frequency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Grade

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r : X → Y} {d : Y → Y} {P : Kernel Y Y} [IsMarkovKernel P]
    {K : Kernel X X} [IsMarkovKernel K] {B : Kernel X Y} [IsMarkovKernel B]
open Shield.Raw (Reading)
open Shield.Frontier (Bounded Reads)
local notation "Check" => Stress.Fixed.Gap.Report.Test
variable {Z : X → ℝ} {M : ℝ} {V : Reading Y} [StandardBorelSpace X] [Nonempty X]
    [MeasurableEq Y] [MeasurableSpace.CountableOrCountablyGenerated Y Y]

variable {D : Y → Y} {Q : Kernel Y Y} [IsMarkovKernel Q]

def Cost (k : X → Y) (V : Reading Y) (B : Kernel X Y) (Z : X → ℝ) :=
  ∀ x x', k x = k x' → ∀ f, Bounded f → Reads V.view f →
    (∫ q, f q ∂B x) - (∫ q, f q ∂B x') ≤ Z x + Z x'

theorem bound (hD : Measurable D) (hr : Measurable r)
    (h : ν.map (fun y => (D y,V.view y)) = (μ ⊗ₘ B).map (fun x => (r x.1,x.2)))
    (hk : K ∘ₘ μ = μ) (ht : ∀ x, ∀ᵐ z ∂K x, r z = r x)
    (hz : Check Z M) (hc : Cost (d ∘ r) V (B ∘ₖ K) Z)
    (hd : Measurable d) (hdD : ∀ y, d (D y) = d y) (hdd : ∀ y, d (d y) = d y)
    (hp : P ∘ₘ ν = ν) (hs : ∀ y, ∀ᵐ z ∂P y, d z = d y) (hx : ∀ y, P (d y) = P y)
    (hDD : ∀ y, D (D y) = D y)
    (hq : Q ∘ₘ ν = ν) (hu : ∀ y, ∀ᵐ z ∂Q y, D z = D y) (hv : ∀ y, Q (D y) = Q y) :
    (∫ y, V.distance (Q y) (P y) ∂ν) ≤ 2 * ∫ x, Z x ∂μ := by
  have he : ν.map (fun y => (d y,V.view y)) =
      (μ ⊗ₘ B).map (fun x => (d (r x.1),x.2)) := by
    have he := congrArg (fun m : Measure (Y × Y) => m.map (Prod.map d id)) h
    rw [Measure.map_map (hd.prodMap measurable_id) (hD.prodMk V.measurable),
      Measure.map_map (hd.prodMap measurable_id) (show Measurable (fun q : X × Y => (r q.1,q.2)) from (hr.comp measurable_fst).prodMk measurable_snd)] at he
    simpa only [Function.comp_def,Prod.map_apply,id_eq,hdD] using he
  obtain ⟨L,hL,hl,el⟩ := average hd (hd.comp hr) he hdd hp hs hx hk
    (fun x => (ht x).mono fun _ h => congrArg d h) hz
  obtain ⟨N,hN,hn,en⟩ := average hD hr h hDD hq hu hv hk ht hz
  have heq : (∫ y, (∫ x, Z x ∂N y) + ∫ x, Z x ∂L y ∂ν) = 2 * ∫ x, Z x ∂μ := by
    rw [integral_add ((hz.averaged N).integrable _) ((hz.averaged L).integrable _),en,el,two_mul]
  refine le_trans ?_ heq.le
  refine integral_mono_ae (V.bounded_distance.integrable _)
    (((hz.averaged N).integrable _).add ((hz.averaged L).integrable _)) ?_
  filter_upwards [hn.fixed,hl.fixed,hn.exact_mean,hl.exact_mean] with y h₁ h₂ h₃ h₄
  obtain ⟨f,hf,hread,hwit⟩ := V.witness (μ := Q y) (ν := P y)
  have htest : Check f 1 := ⟨hf.measurable,fun z => by
    rw [abs_of_nonneg (hf.lower z)]; exact hf.upper z⟩
  rw [hwit,h₃ _ hf hread,h₄ _ hf hread]
  exact Hit.pair (htest.averaged (B ∘ₖ K)) hz
    (h₁.mono fun x hx => h₂.mono fun x' hx' =>
      hc x x' ((congrArg d hx).trans ((hdD y).trans hx'.symm)) f hf hread)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Grade
end
