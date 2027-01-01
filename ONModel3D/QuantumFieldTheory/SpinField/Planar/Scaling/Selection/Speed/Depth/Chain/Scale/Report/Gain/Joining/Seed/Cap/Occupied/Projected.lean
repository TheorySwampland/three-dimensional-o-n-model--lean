module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Product

/-! Construct and evaluate the projected trial for each translated
exterior. A single test of the doubled partition suffices at each depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open MeasureTheory StatisticalMechanics Critical Filter
open Planar.Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Joining.Experiment.Reading (shrink)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Translation.Placement (install Outer margin)
open Meet.Restart (Tight)
open Planar.Recovery.Smooth.Exterior (information)
open Equator.Rigid (normalizedLaw)
open Translation (Tilt)

variable {A : Type} [Fintype A] {m n R N r : ℕ} {v : Site} {Δ τ : ℝ}
    {Y : Reader (Word A m)} {μ : FieldLaw 2} {Z : Finset Site}


variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {C δ H : ℝ} {Q : FieldLaw 2} {K : ℕ} {s : ℕ → ℕ}
    {T : ℕ → Tilt (Word A m)}

def saved (T : Tilt (Word A m)) (v : Site) (R K : ℕ) :=
  T.zone \ StatisticalMechanics.move v (box (Square.erase K (m+R+1)))

def Restores (U : Sensor (Probe → ℝ) (Word A m))
    (B : Sensor (Field 2) (Word A m)) (T : Tilt (Word A m))
    (Δ : ℝ) (v : Site) (R K : ℕ) :=
  ∀ i ∈ saved T v R K, ∀ ω, U.read
    (Reflection.read (reflectedAt Δ) (center Δ m (Square.size (m+R+1)) v ω)) i =
      B.read (shrink Δ m ω) i

omit [Fintype A] [MeasurableSingletonClass A] in
theorem covers (hs : Tendsto s atTop atTop) (T : ℕ → Tilt (Word A m)) (v : Site) (r : ℕ) :
    ∀ᶠ n in atTop, ∀ i ∈ box r, v+i ∈ (T n).zone ∪ box (s n) := by
  filter_upwards [hs.eventually (eventually_subset_box (StatisticalMechanics.move v (box r)))]
    with n hn
  exact fun i hi => mem_union_right _ (hn ((mem_move v i).mpr hi))

omit [MeasurableSingletonClass A] in
theorem restores (hs : Tendsto s atTop atTop) (hk : 2 ≤ K) (hy : Tight Y)
    (d : ∀ n, Outer (normalizedLaw Q) Y n (s n) (T n).zone)
    (v : Site) (R : ℕ) (Δ : ℝ) :
    ∀ᶠ n in atTop, ∃ U, Restores U (install (d n)) (T n) Δ v R K := by
  filter_upwards [covers hs T v (Square.erase K (m+R+1)),
    Inversion.margin_at (Square.size (m+R+1)) v] with n hv hm
  exact channel Δ hy (d n) hm (removable hk _) hv


theorem supplied (hs : Tendsto s atTop atTop) (hk : 2 ≤ K) (hy : Tight Y)
    (d : ∀ n, Outer (normalizedLaw Q) Y n (s n) (T n).zone)
    (h : ∀ n, (T n).Disk δ H) (ht : |τ| < δ)
    (hpair : ∀ v R, ∀ᶠ n in atTop, ∀ U, Restores U (install (d n)) (T n) Δ v R K →
      Nonempty (Pairing ((T n).partition τ).re
        ((two U doubled (T n) (normalizedLaw Q) Δ (saved (T n) v R K)).partition τ).re C R)) :
    Supplied Q Δ T τ s d K C := by
  intro v R
  filter_upwards [covers hs T v (Square.erase K (m+R+1)),restores hs hk hy d v R Δ,
    hpair v R] with n hv hu hh
  obtain ⟨U,hU⟩ := hu
  refine ⟨hv,row U (T n) (saved (T n) v R K) τ,row_measurable ..,?_,?_⟩
  · intro ω
    rw [active_weight (T := T) (s := s) (n := n)]
    exact row_center U (T n) hU τ ω
  rw [paired_partition U doubled (T n) (Z := saved (T n) v R K) ((h n).positive ht) sdiff_subset]
  exact hh U hU

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end
