module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Quarter

/-! Free references at every subwindow. Orthogonal pinning and
rotation symmetry hold both in the infinite state and in the original
finite volume with free boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Twist (quarter)
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Angle

variable {ν μ : ProbabilityMeasure (SpinConfiguration 2)} {C S D Λ : Finset Site} {o : Site} {l d : ℕ}

structure FreeReference (ν μ : ProbabilityMeasure (SpinConfiguration 2)) (D : Finset Site) : Prop extends Reference ν μ D where
  invariant : ∀ C ⊆ D, Invariant betaChi μ C
  orthogonal : ∀ S ⊆ D, ∀ C ⊆ S, channel betaChi μ S C (turn quarter XY.aligned) (aligned C) ≤ 1

namespace FreeReference

theorem full (hν : IsFreeBoundaryState betaChi ν) (D : Finset Site) :
    FreeReference ν ν D :=
  ⟨Reference.full hν D, fun C _ => Invariant.full hν C,
    fun _ _ _ h => Quarter.full betaChi_pos.le h hν⟩

theorem local_free (hν : IsFreeBoundaryState betaChi ν) (hd : neighborhood D ⊆ Λ) :
    FreeReference ν (XY.freeLaw betaChi Λ) D := by
  have hs {A : Finset Site} (h : A ⊆ D) : neighborhood A ⊆ Λ :=
    Finset.Subset.trans (Finset.union_subset_union h (Finset.union_subset_union
      (Finset.image_mono _ (incident_mono h)) (Finset.image_mono _ (incident_mono h)))) hd
  exact ⟨Reference.local_free hν hd, fun _ h => Invariant.local_free _ (hs h),
    fun _ h _ h' => Quarter.local_free betaChi_pos.le h' (hs h)⟩

theorem local_box (hν : IsFreeBoundaryState betaChi ν) (o : Site) (hd : 1 ≤ d) :
    FreeReference ν (XY.freeLaw betaChi (move o (box (128 * d)))) (move o (box d)) := by
  apply local_free hν
  exact (Prediction.surround o d).trans (Prediction.move_inside
    (by rw [Prediction.gap_self]; omega))

theorem mono (a : FreeReference ν μ D) (hs : S ⊆ D) : FreeReference ν μ S :=
  ⟨⟨a.inside.mono hs, fun _ h => a.pair _ (h.trans hs),
    fun _ h => a.centered _ (h.trans hs)⟩, fun _ h => a.invariant _ (h.trans hs),
    fun _ h => a.orthogonal _ (h.trans hs)⟩

theorem wire_le (a : FreeReference ν μ D) (h : C ⊆ D)
    (ht : harmonic betaChi μ D C 1 ≤ 1 / 8) (y : Pattern 2 C) (i : Fin 2) :
    |wire betaChi μ D C y i| ≤ 4 * harmonic betaChi μ D C 1 :=
  wire_harmonic betaChi_pos.le (a.invariant _ h) (a.inside D le_rfl) h ht
    (a.orthogonal D le_rfl C h) y i

theorem signal_le (a : FreeReference ν μ D) (h : C ⊆ D)
    (ht : 0 < harmonic betaChi μ D C 1) (σ : SpinConfiguration 2) (i : Fin 2) :
    |signal betaChi μ D C σ i| ≤ 1 :=
  signal_bound betaChi_pos.le (a.invariant _ h) (a.inside C h).window h ht σ i

theorem per_exterior (a : FreeReference ν μ D) (h : C ⊆ D)
    (ht : 0 < harmonic betaChi μ D C 1) (hs : harmonic betaChi μ D C 1 ≤ 1 / 16)
    (σ : SpinConfiguration 2) :
    error betaChi μ D C (signal betaChi μ D C) σ ≤
      24 * evenLoss betaChi μ D C σ +
      48 * (harmonic betaChi μ D C 2 / harmonic betaChi μ D C 1 ^ 2) *
        (1 - fraction betaChi μ D C σ) +
      480 * harmonic betaChi μ D C 2 ^ 2 :=
  fixed_of_quarter betaChi_pos.le (a.invariant _ h) a.inside h ht hs
    (a.orthogonal D le_rfl C h) σ

end FreeReference

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
