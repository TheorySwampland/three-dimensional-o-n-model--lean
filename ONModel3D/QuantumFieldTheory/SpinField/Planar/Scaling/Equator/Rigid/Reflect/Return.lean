module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Sphere

/-! A local test at a single cluster. The estimates may use
different returns of the lattice law for different arguments. The
joint law of the chosen cluster is determined before applying them. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect

open Critical Critical.Interaction Collision Filter NonGaussian Threshold QFTInfra.Foundation
open FirstZero.Ball (Away)
open Stress.Fusion.Charge (signs)
open UniqueCFT.Kelvin (positions)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {η Δ : ℝ} {m : ℕ} {x : Config 2 (m+m)}
    (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

include hg hν hS hp hQ

theorem Returns.primary (h : Returns ν S p Q) :
    Scales Q (index Q) ∧ Conformal (Magnetic.kernel Q) (index Q) := by
  obtain ⟨u, hu, hl⟩ := realization hν hS hp hQ
  have hv : Tendsto u atTop (visits ν S p Q) :=
    tendsto_inf.mpr ⟨hu, tendsto_comap_iff.mpr hl⟩
  have ha : Along (sites ν ∘ u) (axisIndex ν ∘ u) id (normalizedKernel Q) (index Q) :=
    sites_along hg hν hS hp hu hl
  have hk := normalized_analytic hν hS hp hQ
  apply hg.primary_of_tested hν hS hp hQ
  intro n hn _ l
  have hw := (h.balanced hg hν hS hp hv).patch tendsto_id ha hk hν
    (fun j => sites_lattice ν (u j)) hn l
  exact (hw.unscale (hg.unit hν hS hp hQ)).tested hν hS hp hQ

theorem often_of_primary (hs : Scales Q Δ) (hc : Conformal (Magnetic.kernel Q) Δ)
    (hi : Function.Injective x) (hz : Away x) : Often ν S p Q x := by
  have hK : Conformal (normalizedKernel Q) (index Q) := by
    rw [index_eq hg hν hS hp hQ hs]
    exact normalized_conformal hc
  have he : discrepancy Q x = 0 := by
    rw [discrepancy, sub_eq_zero, channel, channel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have ht : normalizedKernel Q (m+m) l (positions x) =
        FirstZero.Ball.weight (index Q) x * normalizedKernel Q (m+m) l x :=
      (hK _ l x hi).2 hz
    rw [ht, mul_left_comm]
  have ht := visit_limit hg hν hS hp hi hz (Q := Q)
  rw [he] at ht
  have := visits_ne hν hS hp hQ
  intro ε hε
  exact ((ht.eventually_le_const hε).mono fun j hj =>
    (div_le_iff₀ (pow_pos (half_pos (axial_pos hν _)) m)).mp hj).frequently

theorem returns_iff :
    Returns ν S p Q ↔ ∃ Δ, Scales Q Δ ∧ Conformal (Magnetic.kernel Q) Δ := by
  refine ⟨fun h => ⟨_, h.primary hg hν hS hp hQ⟩, ?_⟩
  rintro ⟨Δ, hs, hc⟩ m _
  obtain ⟨x, hx, hz, he⟩ := sphere (m+m)
  refine ⟨x, hx, hz, he, ?_⟩
  filter_upwards [near hz, (UniqueCFT.isOpen_distinct_config _).eventually_mem hx] with _ h₀ hi
  exact often_of_primary hg hν hS hp hQ hs hc hi h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect
