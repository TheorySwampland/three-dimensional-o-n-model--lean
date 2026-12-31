module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cut.Stop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cut.Disjoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Replica
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Pairing

/-! Use the true spin law as the underlying measure for an unchanged
stopped word. Every conditional atom is a measurable private
probability, and the positive floor is inherited from the last
sensor or the last private channel. -/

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

namespace Cut

variable {η : Pattern 2 L.region} {T : Type} {I : Finset T} {F : Slice L I}

variable {κ : ℝ}

theorem signal_measurable (hl : L.Separate) (t : Balance.Track B ρ J b G)
    (r : Experiment.Rows L B) (i : L.Index) (y : B) :
    Measurable fun σ => (signal r ρ.kernel (read L.region σ) i).mass y := by
  have he (η : Pattern 2 L.region) : (signal r ρ.kernel η i).mass y =
      ∑ x, ((r.book t).law η).mass x * (if extract b x i = y then 1 else 0) := by
    have hh := (signal_mean hl t r η i (fun a => if a = y then 1 else 0)).symm
    simpa only [Law.mean,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] using hh
  simp_rw [he]
  exact Finset.measurable_fun_sum _ fun x _ =>
    ((Raw.measurable_law (r.rows t) x).comp (LayerBridge.Exterior.continuous_read _).measurable).mul_const _

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem signal_floor {H : Word B m → Law B}
    (hs : ∀ z d η y, κ ≤ (r.sensor z d η).mass y)
    (hk : ∀ w y, κ ≤ (H w).mass y) (η : Pattern 2 L.region) (i : L.Index) (y : B) :
    κ ≤ (signal (restore r ∅ H) H η i).mass y := by
  have hu (p : Law (Word B m)) : κ ≤ (p.bind H).mass y := by
    rw [Law.bind_mass]
    exact (p.mean_const κ).symm.le.trans (p.mean_mono fun w => hk w y)
  rcases i with ⟨z,d⟩|⟨⟨_|j,z⟩,hz⟩
  · exact hs z d η y
  · exact hu _
  simp only [signal,Experiment.Rows.output,restore,dite_eq_left hz,notMem_empty,ite_false]
  exact hu _

theorem reference_mean (hν : IsFreeBoundaryState betaChi ν) (hl : L.Separate)
    (t : Balance.Track B ρ J b G) (r : Experiment.Rows L B) (p : PricesAt B m Z)
    (k : ℕ) (F : Slice L I) (f : (↥F.bottom → B) → ℝ) :
    (∫ σ, (Law.array (fun i : ↥F.bottom =>
      signal r ρ.kernel (read L.region σ) i.val)).mean f ∂ν.toMeasure) =
      (law t F.bottom (r.restart t p k hν).base).mean f := by
  let a := r.restart t p k hν
  let g : a.State → ℝ := f ∘ stopped F.bottom b
  refine Eq.trans ?_ (law_mean t F.bottom a.base f)
  refine Eq.trans ?_ (((Raw.display a.base).law g).trans (Precision.bare_mean a g)).symm
  exact integral_congr_ae (.of_forall fun σ =>
    ((independent hl t r (read L.region σ) (F.disjoint_bottom hl)).image.mean f).symm)

theorem baseline (hν : IsFreeBoundaryState betaChi ν) (hl : L.Separate)
    (t : Balance.Track B ρ J b G) (r : Experiment.Rows L B) (p : PricesAt B m Z)
    (k : ℕ) (F : Slice L I)
    (hκ : 0 < κ) (hu : κ ≤ 1)
    (hs : ∀ z d η y, κ ≤ (r.sensor z d η).mass y)
    (hk : ∀ w y, κ ≤ (ρ.kernel w).mass y) :
    Base ν.toMeasure (fun σ (i : ↥F.bottom) =>
      signal (restore r ∅ ρ.kernel) ρ.kernel (read L.region σ) i.val)
      (law t F.bottom ((restore r ∅ ρ.kernel).restart t p k hν).base) κ :=
  ⟨hκ,hu,fun _ _ _ => signal_floor hs hk _ _ _,fun _ _ =>
    signal_measurable hl t _ _ _,reference_mean hν hl t _ p k F⟩

end Cut

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
