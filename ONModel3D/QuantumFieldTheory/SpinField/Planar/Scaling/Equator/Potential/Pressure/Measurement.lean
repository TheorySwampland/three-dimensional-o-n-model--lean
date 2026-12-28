module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Pressure.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit

/-! Continuity and order for fixed physical cap experiments from
realizations of the magnetization law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

open Critical NonGaussian
open Selection.Speed (spacing)

namespace Pressure

/-- A fixed positive-length physical test identified along every
realization of the same probe law. -/
structure Measurement (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) where
  mesh : Spacing → ℝ
  field : FieldLaw 2 → ℝ
  limit : ∀ (a : ℕ → Spacing) (P : FieldLaw 2), Vanishing a →
    Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 P) →
      Tendsto (mesh ∘ a) atTop (𝓝 (field P))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {P : FieldLaw 2} {t : ℕ → ℝ}

theorem Measurement.continuous (M : Measurement ν S p)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    ContinuousOn M.field (clusterLaws ν S p) := by
  have h := Orbit.continuousOn_of_moving hν hS hp (F := fun _ => M.field)
    (fun _ => M.mesh) (fun ha hl _ => M.limit _ _ ha hl)
  have hc : Continuous (fun μ : FieldLaw 2 => (spacing 0, μ)) :=
    continuous_const.prodMk continuous_id
  have hm : MapsTo (fun μ => (spacing 0, μ)) (clusterLaws ν S p)
      (univ ×ˢ clusterLaws ν S p) := fun _ hP => ⟨mem_univ _, hP⟩
  exact h.comp hc.continuousOn hm

/-- The fixed impulse and every fixed cap have mesh realizations.
Each comparison of caps may use its own sufficiently small spacing. -/
structure Family (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) where
  impulse : ℝ → ℕ → Measurement ν S p
  cap : ℝ → ℕ → ℕ → Measurement ν S p
  order : ∀ T > 0, ∀ n i j : ℕ, i ≤ j → ∀ᶠ a in atBot,
    (cap T n i).mesh a ≤ (cap T n j).mesh a

namespace Family

variable (F : Family ν S p)

def experiment (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    Experiment (clusterLaws ν S p) where
  impulse T n := (F.impulse T n).field
  cap T n j := (F.cap T n j).field
  impulse_cont T _ n := (F.impulse T n).continuous hν hS hp
  cap_cont T _ n j := (F.cap T n j).continuous hν hS hp
  order := by
    intro Q hQ T hT n i j hij
    obtain ⟨a, ha, hlim⟩ := hQ
    exact le_of_tendsto_of_tendsto ((F.cap T n i).limit a Q ha hlim)
      ((F.cap T n j).limit a Q ha hlim)
      ((Ratio.tendsto_atBot_of_vanishing ha).eventually (F.order T hT n i j hij))

/-- Mesh inequalities for one fixed time test. The constants for
the endpoint errors can depend on the chosen cap. -/
structure Truncation (t : ℕ → ℝ) (T : ℝ) (n : ℕ) where
  value : ℝ → ℕ → ℝ
  central : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ ε > 0, ∃ j,
    ∀ᶠ i in atTop, value a i ≤ (F.cap T n j).mesh (spacing (t i)) + ε
  ends : ∀ j, ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ),
    ∀ᶠ i in atTop, (F.cap T n j).mesh (spacing (t i)) ≤ value a i + C * a

variable {F} {T : ℝ} {n : ℕ}

def Truncation.pressure (h : F.Truncation t T n)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (spacing (t i))) atTop (𝓝 P)) :
    Pressure (F.experiment hν hS hp) P T n where
  impulse := (F.impulse T n).mesh ∘ spacing ∘ t
  cap j := (F.cap T n j).mesh ∘ spacing ∘ t
  value := h.value
  impulse_limit := (F.impulse T n).limit (spacing ∘ t) P
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht) hl
  cap_limit j := (F.cap T n j).limit (spacing ∘ t) P
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht) hl
  central := h.central
  ends := h.ends

end Family

end Pressure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
