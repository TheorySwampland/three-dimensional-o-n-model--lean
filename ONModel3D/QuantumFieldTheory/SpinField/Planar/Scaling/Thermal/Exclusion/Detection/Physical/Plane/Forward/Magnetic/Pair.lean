module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Magnetic.Filter

/-! Choose the two alphabets after fixing the two disjoint
neighborhoods. Each letter approximates the panel spins against
the other region and all true spins outside both neighborhoods. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics Critical Uniqueness QFTInfra.Foundation
open NonGaussian (betaChi)
open Recovery (Cut location)
open Recovery.Block (Contains Generates)
open Recovery.Block.Distance (sample Gap One)
open Recovery.Cell (read Row)
open Metric (thickening)
open Collar (Stable)
open Screen (Accurate)
open scoped Classical Topology

namespace Magnetic

variable {ν : ProbabilityMeasure Patch.Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {U : Ultrafilter ℕ} {h : Realizes ν S p u Q}
    {K E V : Set (Point 2)} {hK : IsCompact K} {s d : ℝ} {v : ℚ} {b : ℕ → Recovery.Cut}

structure Letters (h : Realizes ν S p u Q) (U : Ultrafilter ℕ)
    (K J V W : Set (Point 2)) (d : ℝ) where
  left : Set (Point 2)
  right : Set (Point 2)
  left_open : IsOpen left
  right_open : IsOpen right
  left_inner : K ⊆ left
  right_inner : J ⊆ right
  left_outer : left ⊆ V
  right_outer : right ⊆ W
  b : ℕ → Recovery.Cut
  c : ℕ → Recovery.Cut
  m : ℕ
  k : ℕ
  generates_left : Generates left Q b
  generates_right : Generates right Q c
  first : ∀ᶠ n in (U : Filter ℕ),
    Accurate (Collar.table h left n)
      (Collar.table h right n ∪ Collar.table h (V ∪ W)ᶜ n)
      (fun σ => read b m (Window.normalized h n σ)) d
  second : ∀ᶠ n in (U : Filter ℕ),
    Accurate (Collar.table h right n)
      (Collar.table h left n ∪ Collar.table h (V ∪ W)ᶜ n)
      (fun σ => read c k (Window.normalized h n σ)) d

theorem letters {J W : Set (Point 2)} (h : Realizes ν S p u Q) (hu : (U : Filter ℕ) ≤ atTop)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hK : IsCompact K) (hJ : IsCompact J) (hV : IsOpen V) (hW : IsOpen W)
    (hk : K ⊆ V) (hj : J ⊆ W) (hv : Disjoint V W) (hd : 0 < d) :
    Nonempty (Letters h U K J V W d) := by
  obtain ⟨D,b,hD,h₁,h₂,hb,ha⟩ := regional h hu hν hS hQ hK hV hk hd
  obtain ⟨E,c,hE,h₃,h₄,hc,he⟩ := regional h hu hν hS hQ hJ hW hj hd
  obtain ⟨m,hm⟩ := ha (E ∪ (V ∪ W)ᶜ) (Set.union_subset
    (fun _ h => fun hx => Set.disjoint_left.mp hv hx (h₄ h))
    (fun _ h => fun hx => h (.inl hx)))
  obtain ⟨k,hk'⟩ := he (D ∪ (V ∪ W)ᶜ) (Set.union_subset
    (fun _ h => fun hx => Set.disjoint_left.mp hv (h₂ h) hx)
    (fun _ h => fun hx => h (.inr hx)))
  exact ⟨⟨D,E,hD,hE,h₁,h₃,h₂,h₄,b,c,m,k,hb,hc,hm,hk'⟩⟩

end Magnetic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
