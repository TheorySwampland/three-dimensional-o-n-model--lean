module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral.Inequality
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral.Physical

/-! The spectral existence assumption for the planar four-point
function is replaced by finite tests on physical rows. The energy
is the same as the one controlling the two selected dipoles. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Infrared (Dipole Radial ComparisonAtScale)
open Reconstruction.Spectral (Inequalities inequalities_iff positive_iff)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}
  {η c C : ℝ} {rL : ℕ → Infrared.Row}

namespace Reconstruction.Spectral

/-- Integer labels need only be checked at rational energies.
Approximating from above respects each lower edge of the support. -/
theorem eligible_iff (g : Crossing.Sector) (e : ℝ) (d : Node →₀ ℤ) :
    0 ≤ Finsupp.linearCombination ℤ (mode (g := g) (e := e)) d ↔
    ∀ (l : ℕ) (r : ℚ) (hr : ((r:ℝ),l) ∈ region g e),
      0 ≤ Finsupp.linearCombination ℤ mode d (⟨((r:ℝ),l),hr⟩ : region g e) := by
  refine ⟨fun h l r hr => h ⟨_,hr⟩,?_⟩
  intro h x
  let f := Finsupp.linearCombination ℤ (mode (g := g) (e := e)) d
  have hf : Continuous f := by
    unfold f
    change Continuous (fun x => Finsupp.linearCombination ℤ
      (mode (g := g) (e := e)) d x)
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,zsmul_eq_mul]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (mode_continuous i)
  change 0 ≤ f x
  by_contra! hx
  have ht : ∀ᶠ y in 𝓝 x, f y < 0 := (hf.tendsto x).eventually (gt_mem_nhds hx)
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (lt_add_of_pos_right x.val.1 hδ)
  have he : ((r:ℝ),x.val.2) ∈ region g e :=
    ⟨fun hl => (x.property.1 hl).trans hr.le,fun hg => (x.property.2 hg).trans hr.le⟩
  have hb : (⟨((r:ℝ),x.val.2),he⟩ : region g e) ∈ Metric.ball x δ := by
    change max (dist (r:ℝ) x.val.1) (dist x.val.2 x.val.2) < δ
    rw [dist_self,Real.dist_eq,abs_of_pos (sub_pos.mpr hr)]
    exact max_lt (by linarith) hδ
  exact (h _ _ he).not_gt (hd hb)

end Reconstruction.Spectral

def InequalityTests (S : LatticeFamily) (L : ℕ → Infrared.Row) (P : FieldLaw 2) (η : ℝ)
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
      ∃ p > (0 : ℝ), Radial Y H A (axisDimension Y) (E Y) α p 1 D) ∧
    ComparisonAtScale L P (profile P) E H ∧
    Infrared.Reconstruction L P (profile P) E H A γ

theorem inequalityTests_iff (hS : IsRawField S)
    (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos (profile P)) (ho : Orbit P (profile P) η)
    (hg : Growth η c C) (hc : 0 < c) :
    InequalityTests S rL P η T q u h.pos ↔ ResolutionTests S rL P η := by
  unfold InequalityTests ResolutionTests
  refine forall_congr' fun _ => forall_congr' fun hu => ?_
  obtain ⟨_,_,he⟩ := hu
  refine exists_congr fun H => exists_congr fun A => exists_congr fun E =>
    exists_congr fun α => exists_congr fun γ => exists_congr fun D => ?_
  iterate 5 apply and_congr Iff.rfl
  refine and_congr ?_ Iff.rfl
  refine forall_congr' fun Y => forall_congr' fun hy => and_congr ?_ Iff.rfl
  obtain ⟨⟨_,_,_,hr⟩,hs,_⟩ := he Y hy
  exact (inequalities_iff hS h hT hq hz hl ho hg hc hy hs).trans (positive_iff hr hS hs)

variable {e : FieldLaw 2 → ℝ → ℝ} {Z A D : FieldLaw 2 → ℝ}
  {B K H E r J M : ℝ} {L : ℕ}

theorem Input.of_inequalities (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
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
          InequalityTests S (h.lattice hS) P η (Unit.T ν) 1 u h.pos ∧
          ∃ d > (0 : ℝ), 3/2 - η ≤ 2*d ∧
            Heat.DipoleTests h hν hS hp (Unit.tendsto_T hν hS hp hs) zero_lt_one
              ho.strict.relative d) :
    Input ν S p hS := by
  refine of_blocks hν hS hp hs hB hf hw hJ hM hL hplane ha ht ?_
  intro u Q P h hz hn η C hη hη' hC hg ho
  obtain ⟨hb,hr,htest⟩ := hd u Q P h hz hn η C hη hη' hC hg ho
  have hT := Unit.tendsto_T hν hS hp hs
  exact ⟨hb,(inequalityTests_iff hS h hT zero_le_one hz (axis_limit hν hS hp h hT zero_le_one)
    ho hg.growth (inv_pos.mpr (zero_lt_one.trans_le hC))).mp hr,htest⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
