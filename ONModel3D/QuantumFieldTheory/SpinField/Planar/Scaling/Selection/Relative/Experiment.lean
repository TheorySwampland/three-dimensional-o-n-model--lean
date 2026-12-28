module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Scale

/-! A simultaneous test of stationary force, scalar response and
reciprocity on the same letter system. The first-order test uses
the actual difference of detector readings on probability laws.
The force in every higher test is calculated by the block channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter

open Reference Module Filter MvPowerSeries
open UniqueCFT.Rigidity.Arc (complexSeries complexSeries_constant Dependent scalar)
open scoped Topology

variable {A ι X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {c : ℕ}
    {K : Channel c A} {b : Basis ι ℝ X} {D : Detector A X}
    {p : Pattern A → MvPowerSeries ι ℝ} {q : Letters A}

structure Experiment (K : Channel c A) (b : Basis ι ℝ X) (D : Detector A X)
    (p : Pattern A → MvPowerSeries ι ℝ) (q : Letters A) where
  σ : Type
  I : Type
  l : Filter σ
  nonempty : l.NeBot
  law : σ → I → Letters A
  weight : (ι →₀ ℕ) → σ → (I → ℝ) →ₗ[ℝ] ℝ
  before : Reads l law weight p
  after : Reads l (fun s i => K.push (law s i)) weight
    (fun x => subst (step (force K b D p)) (p x))
  base : ∀ x, Tendsto (fun s => weight 0 s (fun i => frequency (law s i) x)) l (𝓝 (frequency q x))
  fixed : K.push q = q
  first : ∀ i j : ι, Tendsto (fun s => weight (Finsupp.single j 1) s
    (fun z => b.repr (D.read (K.push (law s z)) - D.read (law s z)) i)) l (𝓝 0)

namespace Experiment

variable (h : Experiment K b D p q)

include h in
theorem carries : Carries K p (force K b D p) := by
  let := h.nonempty
  exact h.before.carries h.after

include h in
theorem origin (x : Pattern A) : constantCoeff (p x) = frequency q x := by
  let := h.nonempty
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact tendsto_nhds_unique (h.before x 0) (h.base x)

include h in
theorem zero (i : ι) : constantCoeff (force K b D p i) = 0 :=
  force_zero K b D p q h.origin h.fixed i

include h in
theorem flat (i j : ι) : constantCoeff (pderiv j (force K b D p i)) = 0 := by
  let := h.nonempty
  exact h.before.flat h.first i j

abbrev drift (K : Channel c A) (b : Basis ι ℝ X) (D : Detector A X)
    (p : Pattern A → MvPowerSeries ι ℝ) (i : ι) :=
  complexSeries ι (force K b D p i)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem drift_reading (K : Channel c A) (b : Basis ι ℝ X) (D : Detector A X)
    (p : Pattern A → MvPowerSeries ι ℝ) :
    drift K b D p =
      Residue.Fixed.reading b D (fun v => complexSeries ι (update K _ p ⟨D.sites,v⟩)) -
      Residue.Fixed.reading b D (fun v => complexSeries ι (p ⟨D.sites,v⟩)) := by
  funext i
  rw [drift,force,Pi.sub_apply,map_sub,column_reading,column_reading]
  rfl

include h in
theorem drift_zero (i : ι) : constantCoeff (drift K b D p i) = 0 := by
  rw [drift,complexSeries_constant,h.zero,Complex.ofReal_zero]

include h in
theorem drift_flat (i j : ι) : constantCoeff (pderiv j (drift K b D p i)) = 0 := by
  rw [drift,complexSeries_pderiv,complexSeries_constant,h.flat,Complex.ofReal_zero]

variable [Fintype ι]

theorem pairing {G : X →L[ℝ] X →L[ℝ] ℝ}
    (hr : Balanced K q p (force K b D p) h.zero (fun i j => G (b j) (b i))) :
    FormalPairingTest (drift K b D p) (fun i j => (G (b j) (b i) : ℂ)) :=
  hr.pairing h.origin h.carries

variable [DecidableEq ι] {α : Type} {T : Terminal.Observation ι α}

include h in
theorem generators (hr : Responds K p (force K b D p) T) (hg : Scale.OneLoss T) :
    ∃ r : ℕ, ∃ g : Fin r → (ι → ℝ) → ℝ, (∀ i, AnalyticAt ℝ (g i) 0) ∧
      ∀ z, z ∈ Ideal.span (Set.range fun i => scalar (g i)) ↔ Dependent (drift K b D p) z :=
  hr.generators h.carries h.zero h.flat hg.growth

end Experiment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter
end
