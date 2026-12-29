module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Mirror

/-! The original terminal two-point response and the unsmoothed
prediction vanish for the same magnetic realization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical Critical.Interaction NonGaussian Filter MeasureTheory
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Selection Selection.Observation.Estimate
open Discrete.Change (Uniform VaryRoot)
open Discrete.Change.Coarse (trajectory)
open Discrete (signal vector)
open Peak.Wall (terminal tendsto_terminal initial Table Template)
open Speed (spacing)
open scoped Topology

variable {ν : Grid.Law} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ}
    {k : ℕ} {D A C γ c H b α κ ρ : ℝ} {t : ℕ → ℝ} {hk : 4 ≤ (k:ℝ)}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hA : 0 ≤ A) (ha : Parameters α κ)
    (hU : Uniform ν (Grid.gaussian ν k hk D) A C γ c H b)
    (hr : VaryRoot ν (Grid.gaussian ν k hk D) α κ A C γ c H b)
    (ht : Tendsto t atTop atTop)
    (hl : Tendsto (law ν S (probeUnit ν S p) ∘ spacing ∘ t) atTop (𝓝 Q))
    (hs : Scales Q Δ) (hc : Conformal (Magnetic.kernel Q) Δ)

variable {ξ t₀ K : ℝ}
    {T : Template (signal (trajectory ν k hk D α κ A))}

include hν hS hp hA ha hU hr ht hl hs hc

theorem terminal_mirror (j : Fin 3) :
    let V := trajectory ν k hk D α κ A
    Tendsto (fun i => Shell.mirror ν (vector (spacing (t i)) (V (t i)) j)
      (terminal (t i))) atTop (𝓝 0) := by
  simpa only [initial,one_mul,Nat.floor_natCast] using
    vector_zero hν hS hp hA ha hU hr ht hl hs hc one_pos le_rfl j

theorem terminal_pair (j : Fin 3)
    (hT : Table (trajectory ν k hk D α κ A) T α κ ξ t₀ K)
    (hj : ∀ u, T.X u = vector (spacing u) (trajectory ν k hk D α κ A u) j) :
    let V := trajectory ν k hk D α κ A
    Tendsto (raw ν V j ∘ t) atTop (𝓝 0) ∧
      Tendsto (signal V ∘ t) atTop (𝓝 0) := by
  intro V
  have hz := (terminal_mirror hν hS hp hA ha hU hr ht hl hs hc j).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hz
  have hy : Tendsto (raw ν V j ∘ t) atTop (𝓝 0) := by
    refine hz.congr' ?_
    filter_upwards [ht.eventually (raw_eq hν hT j hj)] with i hi
    rw [Function.comp_apply,hi,hj]
  exact ⟨hy,raw_zero hν hT j hj ht hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
