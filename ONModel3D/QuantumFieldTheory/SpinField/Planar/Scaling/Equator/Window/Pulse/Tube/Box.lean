module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Box.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Box.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh

/-! Entrance from finite boxes to the physical probe trajectory.
The same vanishing sequence gives weak convergence, all magnetic
moments, the strip comparisons and the original contact bound. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Box

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.PulseWord
open UniqueCFT.Entropy.PulseWord.Path Critical NonGaussian Filter Set MeasureTheory Real
open scoped Topology ENNReal

universe u

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {T : Finset Sweep.Site → ℝ} {U : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
  {C d A H E : ℝ} {Q : FieldLaw 2 → ℝ → ℝ → ℝ → ℝ → Prop}
  {Z : FieldLaw 2 → ℝ → ℝ} {ρ : FieldLaw 2 → ℝ}

/-- The constants are uniform over the physical parameters and all
cluster laws. A finite-volume threshold is needed only after the
rectangle and the observation frame have been fixed. -/
theorem probe_lattice (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (h : Box T U R) (ht : TranslationInvariant T)
    (hC : 0 ≤ C) (hd : 0 < d) (ha : ∀ᵐ ω ∂Sweep.law, Bound U R ω C d)
    (hA : 0 ≤ A)
    (hq : ∀ P ∈ clusterLaws ν S p, Magnetic (Q P) (Z P) (ρ P))
    (hm : ∀ P ∈ clusterLaws ν S p, ∀ a : ℕ → Spacing, Vanishing a →
      HasFieldLimit atTop (fun j => Scaling.law ν S (probeUnit ν S p) (a j)) P →
      Lower T (Q P) (fun j => (a j).val⁻¹) ∧ Upper T (Z P) (fun j => (a j).val⁻¹) ∧
      ∀ q : ℝ → ℝ, TendstoLocallyUniformlyOn
        (fun j v => excess T (a j).val⁻¹ ((a j).val⁻¹ * v)) (fun v => v * q v) atTop (Ioi 0) →
      ∀ h : ℝ, ∀ hh : 0 < h, h < H → ∀ ε : ℝ, ∀ hε : 0 < ε, ε < E → ∀ he : ε < 1 / 4,
      ∃ (G : ℝ → ℝ) (b : Rail.Ledger G) (α : Type u) (f : Cut α ℝ≥0∞)
        (r : Path → Path → ℝ≥0∞), (∀ l : ℤ, G (2 * 2 ^ l) ≤ A) ∧
        Line.Detector (Q P 2) b (ρ P) ∧ f.Realizes r ∧ f.Chain ∧ (∀ p v, r p v ≠ ⊤) ∧
        Contact T (fun j => -log (a j).val) r h ∧
        LocalSteps (net (fun p v => (r p v).toReal) (b.correction (Rail.speed hh hε he)))) :
    Lattice (fun v s => arm T v s / v) (reading T) (C / 2 + 1)
      (5 / 2 * (32 * 1536 * A)) (min H 1) (min E (1 / 4)) := by
  have halong (P : FieldLaw 2) (hP : P ∈ clusterLaws ν S p)
      (t : ℕ → ℝ) (h₁ : Tendsto t atTop atTop)
      (h₂ : Tendsto ((Scaling.law ν S (probeUnit ν S p) ∘ Selection.Speed.spacing) ∘ t)
        atTop (𝓝 P)) :=
    hm P hP (Selection.Speed.spacing ∘ t) (tendsto_exp_neg_atTop_nhds_zero.comp h₁)
      (Selection.probe_limit_of_tendsto hν hS hp (a := Selection.Speed.spacing ∘ t)
        (tendsto_exp_neg_atTop_nhds_zero.comp h₁) h₂)
  simp only [Function.comp_apply, Selection.Speed.spacing, log_exp, neg_neg] at halong
  simp only [exp_neg, inv_inv] at halong
  refine Tube.lattice (probe_trajectory hν hS hp) (h.entropy ht) (h.buffered hC hd ha)
    (h.separated hd ha) (h.partition ht hC ha) h.exterior hC hA hq ?_ ?_
  · intro P hP t h₁ h₂
    exact ⟨(halong P hP t h₁ h₂).1, (halong P hP t h₁ h₂).2.1⟩
  · intro P hP t q h₁ h₂ hlim
    exact (halong P hP t h₁ h₂).2.2 q hlim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Box
