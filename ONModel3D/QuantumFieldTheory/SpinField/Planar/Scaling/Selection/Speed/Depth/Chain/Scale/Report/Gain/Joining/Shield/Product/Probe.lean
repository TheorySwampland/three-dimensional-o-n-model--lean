module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Variation

/-! The fixed-depth middle report has the same variation budget as
the finite table of the prefix, the additional band and the newly
read symbol. Allow a second table for the base-point estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open Raw (Probe Evidence)
open StatisticalMechanics
open Trace (cost)

variable {Λ : Finset Site} {W X Y Z A : Type}
    [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    [Fintype X] [Fintype A] {P : Probe Λ W} {p q : X → ℝ}
    {r : W → X} {f : X → Y} {a : X → A} {g : Y → Z}

theorem first_mean [IsFiniteMeasure P.ref.law]
    (h : Display P.ref.law (r ∘ Prod.snd) p)
    (hk : P.known = Evidence.record ((g ∘ f) ∘ r))
    (hf : P.fixed = Evidence.record (f ∘ r))
    (ha : ∀ x y : Pattern 2 Λ × W, a (r x.2) = a (r y.2) → P.read.view x = P.read.view y) :
    2 * (∫ x, P.first x ∂P.ref.law) ≤ cost univ p f a g := by
  exact h.distance P.read ha (f := f) (g := g) (a := a)
    (fun x => P.ref.posterior P.fixed x) (fun x => P.ref.posterior P.known x)
    (fun x => by rw [hf]; exact P.ref.slice r f x)
    (fun x => by rw [hk]; exact P.ref.slice r (g ∘ f) x)

omit [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W] in
private theorem evidence {D E : Evidence W} (hp : D.pins = E.pins) (hc : D.code = E.code) :
    D = E := by
  cases D
  cases E
  cases hp
  cases hc
  rfl

omit [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W] in
theorem join_record (H : W → Y) (E : W → Z) :
    (Evidence.record H).join (Evidence.record E) = Evidence.record (fun w => (H w,E w)) := by
  refine evidence (empty_union _) ?_
  funext x y
  simp only [Evidence.record,Evidence.join,Prod.mk.injEq]

omit [Fintype W] [MeasurableSingletonClass W] in
theorem report_measurable [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {R : W → Y} (hf : P.fixed = Evidence.record R)
    {u : Pattern 2 Λ × W → ℝ} (hu : ∀ x y, P.fixed.same x y → u x = u y) :
    Measurable[MeasurableSpace.comap (R ∘ Prod.snd) inferInstance] u := by
  intro V _
  let S := (R ∘ Prod.snd) '' (u ⁻¹' V)
  refine ⟨S,(Set.toFinite S).measurableSet,?_⟩
  ext x
  constructor
  · rintro ⟨y,hy,he⟩
    have h : P.fixed.same x y := by
      rw [hf]
      exact ⟨fun _ h => (notMem_empty _ h).elim,he⟩
    exact (show u x ∈ V from (hu x y h).symm ▸ (show u y ∈ V from hy))
  exact fun hx => ⟨x,hx,rfl⟩

variable [Fintype Y] [Fintype Z] {H : W → Y} {E : W → Z} {U : W → A}
    {p₀ q₀ : (Y × Z) × A → ℝ} {δ ε : ℝ}

theorem first_of_base [IsFiniteMeasure P.ref.law]
    (h : Display P.ref.law ((fun w => ((H w,E w),U w)) ∘ Prod.snd) p₀)
    (hk : P.known = Evidence.record H) (he : P.extra = Evidence.record E)
    (hu : ∀ x y : Pattern 2 Λ × W, U x.2 = U y.2 → P.read.view x = P.read.view y)
    (hq : ∀ x, 0 ≤ q₀ x)
    (ht : cost univ q₀ Prod.fst Prod.snd Prod.fst ≤ δ)
    (hv : ∑ x, |p₀ x - q₀ x| ≤ ε) :
    2 * (∫ x, P.first x ∂P.ref.law) ≤ δ + 4*ε := by
  have hf : P.fixed = Evidence.record (fun w => (H w,E w)) := by
    rw [Probe.fixed,hk,he,join_record]
  refine (first_mean (P := P) (f := Prod.fst) (a := Prod.snd) (g := Prod.fst)
    h hk hf hu).trans ?_
  exact (cost_change (fun x _ => h.nonneg x) (fun x _ => hq x) Prod.fst Prod.snd Prod.fst).trans
    (add_le_add ht (mul_le_mul_of_nonneg_left hv (by norm_num)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
