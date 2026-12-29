module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Charge

/-! Inner recovery and strict outer estimates for moving disks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Contact

open Filter MeasureTheory Set Real StatisticalMechanics Metric
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Plane (entropy)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t x : ℕ → ℝ}
  {U : Ultrafilter ℕ} {s u v : ℝ} {e : ℝ → ℝ}

open PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}

/-- Two types of comparison on the same net. The first uses only a
strictly separated test and interior limits. The second compares a disk
to a separated test after both have been enlarged. -/
structure Probes (Ω : H) (M : Set ℂ → VonNeumannAlgebra H)
    (t : ℕ → ℝ) (U : Ultrafilter ℕ) : Prop where
  inner : ∀ (ω : ℕ → Circle × ℂ), (∀ i, (ω i).2 ∈ cell) →
    ∀ {s : ℝ} {x : ℕ → ℝ}, Tendsto x U (𝓝 s) →
    ∀ {L R : Set ℂ}, IsOpen L → Sweep.Window L → IsOpen R → Sweep.Window R →
      Disjoint (closure R) (closedBall 0 (exp s) ∪ closure L) →
      Light.Strong (Light.mesh U) ((test t ω R).joint (joint t x ω L)) Ω
        (M R) (join (M (ball 0 (exp s))) (M L))
  outer : ∀ (ω : ℕ → Circle × ℂ), (∀ i, (ω i).2 ∈ cell) →
    ∀ {s : ℝ} {x : ℕ → ℝ}, Tendsto x U (𝓝 s) →
    ∀ {R T : Set ℂ} {r : ℝ}, IsOpen R → Sweep.Window R → IsOpen T → Sweep.Window T →
      exp s < r → closure R ⊆ T → Disjoint (closure T) (closedBall 0 r) →
      ∀ y : ℝ, mutualInfo Ω (M (ball 0 r)) (M T) < y →
      ∀ᶠ j in Light.mesh U, (test t ω R).cost (center t x ω) j < y

theorem Probes.finite (hp : Probes Ω M t U) (hΩ : ‖Ω‖ = 1)
    (ht : Tendsto t U atTop) {R : Set ℂ} (hr : IsOpen R) (hw : Sweep.Window R)
    {a b : ℝ} (hi : closure R ⊆ openWing (exp s) a b) :
    FiniteInfo Ω (M R) (M (ball 0 (exp s))) := by
  obtain ⟨ω,hω⟩ := ae_mem_cell.exists
  have hd : Disjoint (closure R) (closedBall (0 : ℂ) (exp s) ∪ closure (∅ : Set ℂ)) := by
    rw [closure_empty, union_empty]
    exact Set.disjoint_left.mpr fun _ hz hh => (hi hz).2 hh
  have hi' := hp.inner (fun _ => ω) (fun _ => hω)
    (tendsto_const_nhds (x := s)) isOpen_empty ⟨MeasurableSet.empty,Bornology.isBounded_empty⟩
    hr hw hd
  have he : joint t (fun _ => s) (fun _ => ω) ∅ = center t (fun _ => s) (fun _ => ω) := by
    funext i n
    simp [joint,center,magnify]
  rw [he] at hi'
  exact Contact.finite hΩ ht tendsto_const_nhds hw hi (fun _ => ω)
    (hi'.mono le_rfl (le_join_left _ _))

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
