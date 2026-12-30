module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Readout.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Input

/-! True-angle readings after the private letters have been integrated out. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Readout

open MeasureTheory Finset Reference
open Critical Stress.Fixed Carrier
open Carrier.Spin (cellValue)
open Recovery.Letter (Sensor Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width tile center)

open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "θ" => StatisticalMechanics.shift (N := 2)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {V W : Finset Site} {f g : (Site → A) → ℝ} {ℓ : ℕ}
    {P : Sensor A 0 ℓ} {ν : ProbabilityMeasure Ω} {p : Letters A} {κ δ : ℝ}

theorem Reads.value_unit (h : Reads V f) (P : Sensor A 0 ℓ) (σ : Ω) :
    cellValue P f σ ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg h.pos,?_⟩
  exact (integral_mono (Spin.word_integrable h.support ((reader P).given σ)) (integrable_const 1)
    h.unit).trans_eq (by simp)

theorem Reads.value_bounded (h : Reads V f) (P : Sensor A 0 ℓ) :
    IsBoundedObservable (cellValue P f) := Spin.poly_bounded P h.support

theorem Reads.value_support (h : Reads V f) (P : Sensor A 0 ℓ) {D : Set Site}
    (hV : ∀ i ∈ V, (tile 0 ℓ i : Set Site) ⊆ D) : DependsOn (cellValue P f) D := by
  obtain ⟨g,hg⟩ := Spin.poly h.support
  intro σ τ e
  simp only [cellValue,hg]
  exact sum_congr rfl fun y _ => congrArg (·*g y) (prod_congr rfl fun i _ =>
    P.support i.val (y i) fun z hz => e z (hV i.val i.property hz))

theorem Reads.value_mean (h : Reads V f) (hp : Reported ν p P κ δ) :
    (∫ σ, cellValue P f σ ∂ν.toMeasure) = expect p f := by
  obtain ⟨_,hv⟩ := (StatisticalMechanics.eventually_subset_box V).exists
  exact Spin.cell_mean hp (h.support.mono (coe_subset.mpr hv))

theorem Reads.value_mono (hf : Reads V f) (hg : Reads W g) (hle : ∀ w, f w ≤ g w)
    (P : Sensor A 0 ℓ) (σ : Ω) : cellValue P f σ ≤ cellValue P g σ :=
  integral_mono (Spin.word_integrable hf.support _) (Spin.word_integrable hg.support _) hle

theorem Reads.value_mul (hf : Reads V f) (hg : Reads W g) (hd : Disjoint V W)
    (P : Sensor A 0 ℓ) (σ : Ω) :
    cellValue P (f*g) σ = cellValue P f σ * cellValue P g σ :=
  Spin.zone_mul (reader P) σ hd hf.support hg.support

theorem Reads.pair (hf : Reads V f) (hg : Reads W g) (hd : Disjoint V W)
    (hp : Reported ν p P κ δ) :
    expect p (f*g) = ∫ σ, cellValue P f σ * cellValue P g σ ∂ν.toMeasure := by
  rw [← (hf.mul hg).value_mean hp]
  exact integral_congr_ae (.of_forall (hf.value_mul hg hd P))

theorem Reads.pair_le (hf : Reads V f) (hg : Reads W g)
    {W' : Finset Site} {g' : (Site → A) → ℝ} (hg' : Reads W' g')
    (hle : ∀ w, g w ≤ g' w) (hd : Disjoint V W') (hp : Reported ν p P κ δ) :
    expect p (f*g) ≤ ∫ σ, cellValue P f σ * cellValue P g' σ ∂ν.toMeasure := by
  rw [← hf.pair hg' hd hp]
  exact integral_mono (Spin.word_integrable (hf.mul hg).support _)
    (Spin.word_integrable (hf.mul hg').support _)
    (fun w => mul_le_mul_of_nonneg_left (hle w) (hf.pos w))

end Readout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
