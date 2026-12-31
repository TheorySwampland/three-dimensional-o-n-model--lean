module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Compare
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! For a tangent stationary arc the extra neutral slot gives an admissible magnetic insertion with the prescribed local scalar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion

open Selection.Return.Local Selection.Return.Local.Response
open Letter.Period.Magnetic.Axis Letter.Period.Magnetic.Axis.Mixed

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)




open UniqueCFT.Rigidity.Arc (RealJet)
open UniqueCFT.Rigidity.Profile (Vector Cutoff separation radialCut radialCut_cutoff)
open UniqueCFT.Rigidity.Ward (WardLaw pairAt logRadius)
open Letter.Packet.Field.Low (Outer)
open Smooth (Available Label Region separated)
open Short.Spin (Seed label Prepared)
open NonGaussian (betaChi)
attribute [local instance] jetGroup jetSpace jetComplete

variable {a M} {n q : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) {α : ℝ} {V : Spectrum s 3} {f : Seed v}
    {t : MvPowerSeries (Fin r) ℝ} {ν : Collision.State} {S₀ : LatticeFamily} {g : RealTest}


open UniqueCFT.Rigidity
local notation "Y" => labels p w (label V f)

open MeasureTheory
open UniqueCFT.Rigidity.Profile (extend place)
open Ward (extendSlots)
open Smooth (positions)

variable (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n) (V f)

def source (x : Region q) (k : Fin q → Fin 2) (z : Vector) :=
  incoming a M Y (lower a M ψ) q (extend x z)
    (extendSlots (fun i => color r n (k i)) (pad r n u))

def weight (x : Region q) (k : Fin q → Fin 2) :=
  Pair.jetRead a M (lower a M ψ) (Smooth.kernel a M (label V f ∘ k) x)

theorem weight_eq (x : Region q) (k : Fin q → Fin 2) :
    mixed a M Y (lower a M ψ) q x (fun i => color r n (k i)) = weight V f ψ x k := by
  rw [show (fun i => color r n (k i)) = (fun i => spin r n (Pi.single (k i) 1)) from rfl,
    Mixed.magnetic p w V f _ x k (fun _ => 1),prod_const_one,one_mul]
  rfl

variable {V f u ψ} (hp : Prepared a V f t α) (hu : Moves a M w ψ u)
    {θ : Vector → Jet ℂ n} (hθ : Principal (V := V) (f := f) p w ψ u θ)

include hp hu hθ in
set_option maxHeartbeats 1000000 in
theorem admissible (hl : Laws p w V f t (lower a M ψ)) {x : Region (q+2)} (hx : x ∈ separated (q+2))
    (k : Fin (q+2) → Fin 2) (d : Fin (q+2) → ℝ) (hd : ∀ i, 0 < d i) :
    Admissible (positions x) d (source p w V f ψ u x k)
      (fun z => θ z * weight V f ψ x k) := by
  have h := hp.available
  let c i := color r n (k i)
  refine ⟨hx,hd,fun i => ?_,?_,fun i => ?_⟩
  · obtain ⟨T₀,h₀⟩ := spin_series p w ψ u V f h c i (Pi.single (k i) 1) rfl
      (K := {x}) isCompact_singleton (Set.singleton_subset_iff.mpr hx)
    obtain ⟨L⟩ := h.2 (max 3 T₀) (le_max_left _ _)
    obtain ⟨ε,_,he,_,hl⟩ := (h₀ _ (le_max_right _ _) L).local_bound
    exact ⟨ε,he,(hl x (Set.mem_singleton _)).1⟩
  · have hreg := restrict_regular (projection r n) (regular_extra a M Y (lower a M ψ) h (q := q+2))
    have htail := projected_tail (rate_nilpotent w (lower a M ψ)) (pad r n) (left r n)
      (fun x => (both_pad _ (spinRate (lower a M ψ) t) x).symm) (more p w hl q)
      (fun _ hy => extra_joint Y (lower a M ψ) h hy)
    have hs : x ∈ (separation (Fin (q+2))).region := by rw [region_separated]; exact hx
    have ht : Tendsto (fun t : ℝ => (2+1)*t) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using
        (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul (2+1)
    filter_upwards [self_mem_nhdsWithin,ht.eventually
      (gt_mem_nhds (show 0 < (separation _).val x from hs))] with ε he hε
    exact Ward.integrand_integrable hreg htail radialCut_cutoff he (x := x) hε (pad r n u) c
  · obtain ⟨ε,he,hi⟩ := contact p w hu hp hθ hx c i (Pi.single (k i) 1) rfl
    rw [← weight_eq p w]
    exact ⟨ε,he,hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
