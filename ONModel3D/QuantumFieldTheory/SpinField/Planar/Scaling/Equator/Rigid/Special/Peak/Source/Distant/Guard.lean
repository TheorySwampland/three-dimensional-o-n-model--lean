module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Charge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The aperture ratio and the error exponent are chosen once for
the state. The estimate is uniform for both physical holes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Stress.Fixed Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {F : Frame} {B d r u v w b M C a q l σ K H E x : ℝ} {z : Site}
    {f g ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν} {Y : Hole}

open Source.Distant
open Source.Tail.Band (Guard Allow)
variable {R U N τ δ : ℝ}

open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
variable {ν : Construction.Mesh.Grid.Law} {c : Primitive.Control} {D p η : ℝ}

theorem restore (hν : IsFreeBoundaryState betaChi ν) {A : ℝ} (hA : 1 ≤ A)
    (S : Shell ν A c) {δ : ℝ} (hδ : 0 < δ) : Restore S δ := by
  obtain ⟨U,hU,hu⟩ := Source.Tail.Band.allow hν hA
  obtain ⟨b,hb⟩ := opening S
  obtain ⟨N,ht⟩ := ready_time c hb.unit.1
  let η := min δ 1
  have hη : η ∈ Ioc (0:ℝ) 1 := ⟨lt_min hδ one_pos,min_le_right ..⟩
  refine ⟨min b η,lt_min hb.unit.1 hη.1,?_⟩
  intro e he p hp D hD
  let K := max (10^10:ℝ) (totalCost S b U η)
  refine ⟨K,le_max_left ..,N,?_⟩
  intro F h W M a q l m hM hW _ _ _ hsmall _ R hr d hd hx z f ω hf hv hh H hH hc u hi
  subst ν
  exact charge hA hW hu hU hb (ht M hM)
    (hsmall.trans (he.2.trans (min_le_left ..))) hη (min_le_left ..)
    (hp.2.trans (min_le_right ..)) (le_max_right ..)
    ((le_max_left ..).trans hr.1) hr.2 hd hx hf hv hh hH hc hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
