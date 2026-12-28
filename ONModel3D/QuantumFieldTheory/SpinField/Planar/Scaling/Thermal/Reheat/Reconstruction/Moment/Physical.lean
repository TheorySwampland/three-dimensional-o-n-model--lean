module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment.Probe

/-! The spectral inputs to the heated channel are ordinary tests on
finite lists of lattice readings. In the signed dipole test the
reference value and every required difference use the same mesh. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Infrared (Dipole ComparisonAtScale)
open Reconstruction.Spectral (Inequalities)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}
    {η c C : ℝ} {rL : ℕ → Infrared.Row}

def ProbeTests (S : LatticeFamily) (L : ℕ → Infrared.Row) (P : FieldLaw 2) (η : ℝ)
    (T : ℕ → ℝ) (q : ℝ) (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) : Prop :=
  ContinuousOn axisDimension (Infrared.cluster P (profile P)) →
  (∃ ε > (0 : ℝ), ∀ Y ∈ Infrared.cluster P (profile P), Y ∈ family S ∧
    Scales Y (axisDimension Y) ∧ 1/2 + ε ≤ axisDimension Y ∧ axisDimension Y + ε ≤ 3/4 ∧
    Strict (profile Y) η ∧ Conformal (componentKernel Y) (axisDimension Y)) →
  ∃ (H A : Dipole) (E : FieldLaw 2 → ℝ) (α γ D : ℝ),
    Geometry H A ∧ LowerSemicontinuousOn E (Infrared.cluster P (profile P)) ∧
    0 < α ∧ 0 < γ ∧ 0 < D ∧
    (∀ Y ∈ Infrared.cluster P (profile P),
      Inequalities T q u hu P Y (E Y) ∧
      Reconstruction.Moment.Probe S T q u hu P Y H A (axisDimension Y) (E Y) α D) ∧
    ComparisonAtScale L P (profile P) E H ∧
    Infrared.Reconstruction L P (profile P) E H A γ

theorem probeTests_iff (hS : IsRawField S)
    (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos (profile P)) (ho : Orbit P (profile P) η)
    (hg : Growth η c C) (hc : 0 < c) :
    ProbeTests S rL P η T q u h.pos ↔ MomentTests S rL P η T q u h.pos := by
  unfold ProbeTests MomentTests
  refine forall_congr' fun _ => forall_congr' fun _ => ?_
  refine exists_congr fun H => exists_congr fun A => exists_congr fun E =>
    exists_congr fun α => exists_congr fun γ => exists_congr fun D => ?_
  iterate 2 apply and_congr Iff.rfl
  refine and_congr_right fun hα => ?_
  iterate 2 apply and_congr Iff.rfl
  refine and_congr ?_ Iff.rfl
  exact forall_congr' fun _ => forall_congr' fun hy =>
    and_congr Iff.rfl (Reconstruction.Moment.probe_iff hS h hT hq hz hl ho hg hc hy hα)

variable {e : FieldLaw 2 → ℝ → ℝ} {Z A D : FieldLaw 2 → ℝ}
  {B K H E r J M : ℝ} {L : ℕ}

theorem Input.of_probes (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hs : Unit.OnClusters ν S p (Set.Iio (11 / 4)))
    (hB : Current.BoundedTwist)
    (hf : ∀ᶠ N in atTop, ∃ k > 0, ∃ F ≥ (0 : ℝ), ∀ᶠ n in atTop,
      Dose.Prediction.Local ν (Unit.T ν) N n 12 k (11 / 4) F)
    (hw : Length.Remote.Peaks J M L) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hL : 4 ≤ L)
    (hplane : Plane S e Z B K H E) (ha : AxisReading S (quotient e) Z D A r)
    (ht : AngularTests S (secant (quotient e) Z))
    (hd : ∀ (u : ℕ → ℕ) (Q P : FieldLaw 2) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P),
      Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0) →
      IsNondegenerate P → ∀ η C : ℝ, 0 < η → η ≤ 1/4 → 1 ≤ C →
        Length.Return.Powers 1 η C → ∀ ho : Orbit P (profile P) η,
          (∃ V : Set (Point 2), IsOpen V ∧ V.Nonempty ∧ 0 ∉ V ∧
            BlockTests (Unit.T ν) 1 u h.pos V) ∧
          ProbeTests S (h.lattice hS) P η (Unit.T ν) 1 u h.pos ∧
          ∃ d > (0 : ℝ), 3/2 - η ≤ 2*d ∧
            Heat.DipoleTests h hν hS hp (Unit.tendsto_T hν hS hp hs) zero_lt_one
              ho.strict.relative d) :
    Input ν S p hS := by
  refine of_moments hν hS hp hs hB hf hw hJ hM hL hplane ha ht ?_
  intro u Q P h hz hn η C hη hη' hC hg ho
  obtain ⟨hb,hr,htest⟩ := hd u Q P h hz hn η C hη hη' hC hg ho
  have hT := Unit.tendsto_T hν hS hp hs
  exact ⟨hb,(probeTests_iff hS h hT zero_le_one hz (axis_limit hν hS hp h hT zero_le_one)
    ho hg.growth (inv_pos.mpr (zero_lt_one.trans_le hC))).mp hr,htest⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
