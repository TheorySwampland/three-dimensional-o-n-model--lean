module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Replacement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Annulus

/-! Recover the oriented heat prediction with the true one-bond unit.
The same annular tests approximate two different sequences realizing
one magnetic field law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed
open scoped Topology

variable {ν : Bond.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {u v : ℕ → ℕ} {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i} {Q : FieldLaw 2}

open Bond
open NonGaussian (betaChi)
open scoped InnerProductSpace BoundedContinuousFunction

/-- The L² error is measured after projecting the lattice bond
to the inner sphere of the annulus. -/
def deviation (ν : Bond.State) (hS : IsRawField S) (p : RealTest)
    (n : ℕ) (hn : 0 < n) (a : ℝ) (F : Bond.Test) : ℝ :=
  ‖-(Unit.p ν n)⁻¹ • P ν (width a n) 0 - read ν hS p (reciprocal n hn) F‖

variable {A : Bond.Annulus} {J : ℝ → ℝ} {a e ε : ℝ}

/-- The normalization factor is common to all realizing sequences. -/
private theorem distance_limit (hν : IsFreeBoundaryState betaChi ν)
    (h : A.Selects ν hS p Q J) (hu' : Tendsto u atTop atTop)
    (hc : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S p) (reciprocal (u i) (hu i))) Q)
    (hl : A.Converges Q) (he : (h.profile.line hl).Dimension e)
    (ha : 0 < a) (F : Bond.Test) :
    Tendsto (fun i => deviation ν hS p (u i) (hu i) a F) atTop
      (𝓝 ‖(-((a/4)^(-e))) • A.sphere Q a - probe Q F‖) := by
  obtain ⟨hl',hd⟩ := h.directed hν hu' hc
  have hv : Tendsto (fun i => width a (u i) / u i) atTop (𝓝 (a/4)) := by
    refine tendsto_const_nhds.congr fun i => ?_
    have hn : (u i:ℝ) ≠ 0 := (Nat.cast_pos.mpr (hu i)).ne'
    unfold width
    field_simp
  have hx := hd.insertion hν hu' hc.1 (show (h.profile.line hl').Dimension e from he)
    (by positivity : 0 < a/4) hv
  rw [show 4*(a/4) = a by ring] at hx
  have ht := (((hx.const_smul (-1)).sub (strong_read hS p hu ν Q F)).norm hc.1)
  simpa only [neg_smul,one_smul,Annulus.Profile.line,deviation] using ht

theorem common_annulus (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (ha : AnnularSource ν hS p) (hu' : StrictMono u) (hv' : StrictMono v)
    (hc : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S p) (reciprocal (u i) (hu i))) Q)
    (hd : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S p) (reciprocal (v i) (hv i))) Q)
    (ha' : 0 < a) (hε : 0 < ε) :
    ∃ F : Bond.Test, Bond.Annular a F ∧
      (∀ᶠ i in atTop, deviation ν hS p (u i) (hu i) a F < ε) ∧
      (∀ᶠ i in atTop, deviation ν hS p (v i) (hv i) a F < ε) := by
  have hQ : Q ∈ clusterLaws ν S p := ⟨_,vanishing_reciprocal hu' hu,hc.1⟩
  obtain ⟨A,J,_,_,_,hs,_⟩ := ha Q hQ
  obtain ⟨hl,e,he⟩ := hs.dimension hν hp hQ
  let z := -((a/4)^(-e))
  obtain ⟨m,hm,ht⟩ := ((A.support a ha' 1 zero_lt_one).and
    (Metric.tendsto_nhds.mp ((hl ha').const_smul z) ε hε)).exists
  let F := z • A.outer a m
  have hF : Bond.Annular a F := fun ω η he => congrArg (z • ·) (hm.1 ω η he)
  have hl' : ‖z • A.sphere Q a - probe Q F‖ < ε := by
    rw [show probe Q F = z • probe Q (A.outer a m) from
      map_smul (BoundedContinuousFunction.toLp 2 Q.toMeasure ℝ) z (A.outer a m),
      ← dist_eq_norm,dist_comm]
    exact ht
  exact ⟨F,hF,(distance_limit hν hs hu'.tendsto_atTop hc hl he ha' F).eventually_lt_const hl',
    (distance_limit hν hs hv'.tendsto_atTop hd hl he ha' F).eventually_lt_const hl'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
end
