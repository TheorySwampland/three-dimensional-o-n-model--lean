module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Shift

/-! Combine all cuts on the common initial window. The
indicator of the marked letter and the remote score remain
unchanged while the retained interactions and the valid cut
depend on the deletion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross

open Reference Reference.LocalTest Critical
open Meet.Reading
open Meet.Reading.Orbit hiding weight
open Meet.Reading.Orbit renaming weight → stageWeight
open Insertion (Supported Moderate Small moment moment_nonneg)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MeasureTheory Filter Finset
open Magnetic.Word.Density (cylinder space)
open scoped Classical RealInnerProductSpace Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ}
    {Q : FieldLaw 2} {Δ : ℝ} {v : Letter.Packet.Field.Model Q Δ m A}

open Moment (size size_nonneg)
open Insertion (crop crop_supported)


open Reference.Action.Series
open Letter.Packet.Field (Model)
open Letter.Packet.Field.Low (Setup)
open Magnetic.Word.Density (weight_nonneg weight_mul)


open Insertion (Close)
open Insertion.Variation (local_size)

open Module MvPowerSeries
open Profile (Realizes scalar)
open Letter.Center (reading)
open Letter.Period (StationaryCoordinates)
open UniqueCFT.Rigidity.Arc (Jet QuotientRing read_box complexSeries)
open WordJet (Direction testNorm)
variable {r : ℕ} {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {ρ : MvPowerSeries (Fin r) ℝ →+* Direction} {φ : Terminal.Arc (Fin r)}
    {M : ℕ}

local notation "R" => MvPowerSeries (Fin r) ℝ


variable (hr : Realizes ρ φ) (ha : IsLocalHom φ)
    (hk : ∀ i, ∀ j ≤ M, PowerSeries.coeff j (φ (complexSeries _ (a.drift i))) = 0)

open Exterior (piece link retained multiplier piece_mul all_retained)
open WordJet.Shield (weight)


open Recovery.Layer.Band.Tree (combine)
open StatisticalMechanics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {D k L N R₀ : ℕ}

open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open WordJet.Shield (mix)
open Exterior (fee retained_bound)
variable (P : Place D L N R₀) (K : Site → Word A R₀ → Law A) (hL : L ≤ N)
    {p n : ℕ} {m₀ H : Full A A R₀ L N → ℝ}
    {δ T B : ℝ}

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem Inner.mono (hi : Inner p m₀) (h : p ≤ n) : Inner n m₀ :=
  fun x y hxy => hi x y fun i hx => hxy i
    (Cut.box_subset (show combine p R₀ ≤ combine n R₀ from
      Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _) hx)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem Outer.mono (ho : Outer n H) (h : p ≤ n) : Outer p H :=
  fun x y he hxy => ho x y he fun i hx => hxy i (fun h' => hx
    (Cut.box_subset (show combine p R₀ ≤ combine n R₀ from
      Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _) h'))

set_option maxHeartbeats 700000 in
include hr ha hL in
theorem deletion (hgap : 2 * Nat.sqrt D ≤ gap k L * width R₀)
    (hm : ∀ x, |m₀ x| ≤ 1) (hH : ∀ x, |H x| ≤ 1)
    (hi : Inner (L/2) m₀) (ho : Outer L H)
    (hmix : ∀ i : Fin (k+1),
      mix univ (reduced K v.q.toMeasure (low L i) (high_le L i) hL) label exchange δ)
    (hb : ∀ U ⊆ box D, fee a ρ k 4 D U ≤ B)
    (ht : 0 < T) (hd : 0 ≤ δ) (hB : 0 ≤ B) :
    |PowerSeries.coeff k (determinant (actual K v.q.toMeasure hL) Prod.fst
      (multiplier a ρ D ∘ P.view) m₀ H)| ≤
        2^(k+1) * (T*δ + 2*(2*B)/T) := by
  let t := tag k D P.z R₀ L
  have h := restore (a := a) hr ha (actual K v.q.toMeasure hL) Prod.fst m₀ H D P.view t
    (k := k) (by simp) (show 0 ≤ T*δ + 2*(2*B)/T by positivity)
  rw [Fintype.card_fin] at h
  refine h fun S i hi' => ?_
  let U := kept D t S
  have hU : U ⊆ box D := fun _ hu => (mem_kept.mp hu).1
  have hh := view_push P K v.homogeneous hL
    (fun x => testNorm k 1 (retained a ρ D U x)^4)
  exact single K v.q.toMeasure (show low L i ≤ high L i from Nat.le_add_right ..)
    (high_le L i) hL (hmix i) hm hH (hi.mono (low_le L i)) (ho.mono (high_le L i))
    (P.separated hgap hi') ht k (hh.trans_le (hb _ hU))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross
end
