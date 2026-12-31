module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Observer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A linear test of one insertion outside two protected regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Critical.Interaction (Scales)
open Equator.Rigid (normalizedKernel)
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (Primary)
open Planar.Stress.Visible.Spin (Family)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ R₀ : ℝ} {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν}

structure Dual (hν : IsFreeBoundaryState betaChi ν) (F : LatticeFamily) (p : RealTest)
    (Q : FieldLaw 2) (R₀ r : ℝ) (a : Point 2) (Λ : Table →ₗ[ℝ] ℝ) : Prop where
  bound : ∀ B > (0:ℝ), ∃ K ≥ (1:ℝ), ∀ {v : Point 2} {ρ M : ℝ} {Z : Table},
    0 < ρ → Z ∈ Clean (ball 0 ρ) → 10*(R₀+ρ) < ‖v‖ → 10*(r+ρ) < dist v a →
    ‖v‖ + ρ ≤ B → Priced hν F p Q Z ρ M → |Λ (place v Z)| ≤ K*M

namespace Dual

def Free (R₀ r : ℝ) (a y : Point 2) : Prop := 10*R₀ < ‖y‖ ∧ 10*r < dist y a

theorem isOpen_free (R₀ r : ℝ) (a : Point 2) : IsOpen {y | Free R₀ r a y} :=
  (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_const (continuous_id.dist continuous_const))

structure View (hν : IsFreeBoundaryState betaChi ν) (F : LatticeFamily) (p : RealTest)
    (s : System Q Δ)
    (T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3))
    (W : Fin 3 → Fin 3 → Table) (κ M δ R₀ r : ℝ) (a : Point 2) (Λ : Table →ₗ[ℝ] ℝ) : Prop where
  raw : IsRawField F
  probe : p ≠ 0
  fixed : ∀ t, Equator.Orbit.timeAct p t Q = Q
  cluster : Q ∈ clusterLaws ν F p
  scales : Scales Q Δ
  dimension : 0 ≤ Δ
  size : 0 < R₀
  remote : 0 < r
  stress : Stress s T
  templates : Templates hν F p s T W κ M δ
  observer : Dual hν F p Q R₀ r a Λ

variable {W : Fin 3 → Fin 3 → Table} {κ M δ r ρ : ℝ} {a y : Point 2}

theorem View.base (S : View hν F p s T W κ M δ R₀ r a Λ) :
    Traction.View hν F p s T W κ M δ R₀ 0 := by
  refine ⟨S.raw,S.probe,S.fixed,S.cluster,S.scales,S.dimension,S.size,S.stress,S.templates,⟨?_⟩⟩
  intro B _
  refine ⟨1,le_rfl,?_⟩
  intro n v q C Z h _ hc
  simp only [LinearMap.zero_apply,abs_zero,one_pow,one_mul]
  exact Finset.prod_nonneg fun i _ => (hc i).nonneg S.cluster (h.size i).le

theorem compact_margin {L : Set (Point 2)} (hL : IsCompact L) (h : ∀ y ∈ L, Free R₀ r a y) :
    ∃ ρ > (0:ℝ), ∀ y ∈ L, 10*(R₀+ρ) < ‖y‖ ∧ 10*(r+ρ) < dist y a := by
  rcases L.eq_empty_or_nonempty with he|he
  · exact ⟨1,one_pos,by simp [he]⟩
  obtain ⟨x,hx,h₁⟩ := hL.exists_isMinOn he continuous_norm.continuousOn
  obtain ⟨z,hz,h₂⟩ := hL.exists_isMinOn he (continuous_id.dist (continuous_const (y := a))).continuousOn
  refine ⟨min ((‖x‖-10*R₀)/20) ((dist z a-10*r)/20),
    lt_min (by linarith only [(h x hx).1]) (by linarith only [(h z hz).2]),fun y hy => ⟨?_,?_⟩⟩
  · have hh : ‖x‖ ≤ ‖y‖ := h₁ hy
    linarith only [(h x hx).1,hh,min_le_left ((‖x‖-10*R₀)/20) ((dist z a-10*r)/20)]
  · have hh : dist z a ≤ dist y a := h₂ hy
    linarith only [(h z hz).2,hh,min_le_right ((‖x‖-10*R₀)/20) ((dist z a-10*r)/20)]

theorem at_point (S : Dual hν F p Q R₀ r a Λ) (hy : Free R₀ r a y) :
    ∃ ρ > (0:ℝ), ∃ K ≥ (1:ℝ), ∀ {M : ℝ} {Z : Table},
      Z ∈ Clean (ball 0 ρ) → Priced hν F p Q Z ρ M → |Λ (place y Z)| ≤ K*M := by
  obtain ⟨ρ,hρ,hm⟩ := compact_margin (isCompact_singleton (x := y)) (by simpa using hy)
  obtain ⟨K,hK,hb⟩ := S.bound (‖y‖ + ρ) (by positivity)
  exact ⟨ρ,hρ,K,hK,fun hZ => hb hρ hZ (hm y rfl).1 (hm y rfl).2 le_rfl⟩

end Dual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
