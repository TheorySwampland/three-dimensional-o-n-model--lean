module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Chart.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Common

/-! Identify the entire normalized profile and choose one common
experiment on all later visits. Only the stationary word chart and
its channel transport are needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Chart

open Filter Finset Module Reference Meet
open Meet.Detection Meet.Posterior Meet.Trajectory Meet.Resolvent
open FormalMultilinearSeries
open Layer.Word (profile)
open scoped Topology
open MvPowerSeries Reference.Substitution
open UniqueCFT.Rigidity.Approx (coeff_taylor letter counts)
open scoped Classical
open Layer.Word (Equilibrium Common)
open Meet.Green

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Reading.Tests A E}
    {r : Row B X} {D D' : Detector A X} {u : E →L[ℝ] ℝ}
    {P : ℤ → FormalMultilinearSeries ℝ X (X × (E →L[ℝ] ℝ))}
variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ X)
    [MeasurableSpace A] {q : Letters A} {k : ℕ} {K : Channel k A}
variable [MeasurableSingletonClass A] [Nonempty A] [CompleteSpace X] [FiniteDimensional ℝ X]

theorem common (Q : Reading.Sample B q) (D : Detector A X)
    (hf : K.push q = q) (hd : r.forward D = FormalMultilinearSeries.id ℝ X 0)
    (hs : ∀ x, first (r.forward (D.pull K)) x = x)
    (he : Letter.Carries K (words b q r) (Letter.force K b D (words b q r)))
    (h : Equilibrium Q D (Row.neutral hs) (r.posterior Q.law) (r.backward Q.law) Q.law)
    (Λ : Reading.Exhaustion) :
    ∃ P : ℤ → FormalMultilinearSeries ℝ X (X × (E →L[ℝ] ℝ)),
      Kernel.Normalized (r.forward (D.pull K)) (r.posterior Q.law) Q.law B.mass
        (B.cylinders.operator D) P ∧ profile b B q P 0 = words b q r ∧
      profile b B q P 1 = Letter.update K _ (words b q r) ∧
      (∀ j x, profile b B q P (j+1) x =
        subst (Letter.step (Letter.force K b D (words b q r))) (profile b B q P j x)) ∧
      Common b K D q (profile b B q P) := by
  obtain ⟨r₀,P,hu,hr,hp⟩ := h.reference
  have h₀ := initial (q := q) b hp Q.law_one hd
  have hnext := next hp Q.law_one hd
  have hQ : Mild atTop (Kernel.stationary h.zero h.fixed).law := Mild.const _ Q.law
  have ht : Tendsto Λ.box atTop atTop := Layer.exhaustion Λ le_rfl
  have ha := Layer.Word.stationary Q hu
  have hlim := Layer.Word.profile_limit b hr hu hQ tendsto_const_nhds tendsto_const_nhds ha
  have hbase := hlim.base (B.cylinders.word_bound hQ hu.growth) tendsto_const_nhds
    tendsto_const_nhds ha
  have htr (j : ℤ) (x : Letter.Pattern A) : profile b B q P (j+1) x =
      subst (Letter.step (Letter.force K b D (words b q r))) (profile b B q P j x) := by
    rw [hlim.translate hr (fun i y => (hbase i y).trans (hbase 0 y).symm),Layer.Word.step,
      hnext,step b hf hd]
  have h₁ : profile b B q P 1 = Letter.update K _ (words b q r) := by
    funext x
    rw [he x,← h₀]
    exact (htr 0 x).trans (by rw [h₀])
  refine ⟨P,hp,h₀,h₁,htr,?_⟩
  obtain ⟨e,τ,hτ,ha,hb⟩ := hlim.experiment hr hu (hlim.projective 0) hf hbase
    (by rw [h₀,h₁]) ht
  exact Layer.Word.common e τ hlim hτ ha hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Chart
