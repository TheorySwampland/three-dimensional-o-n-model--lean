module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect.Ray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect.Push

/-! Vanishing of all long-table tangents propagates through the
common moment functional to all short-table printed entries. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect

open Critical Filter
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Selection.Return.Local
open Smooth (Available Label Region separated kernel)
open Letter.Period.Magnetic.Short
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Period.Separated (project)
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} (u : Fields a α) (M : ℕ)
    {κ J : Type} {H : Frame κ} [CommRing J] [Algebra ℝ J]
    {φ ψ : Letter.Period.Separated.Quotient a.drift M →ₐ[ℝ] J}

local notation "χ" => u.charge M
local notation "π₀" => project a.drift M
local notation "U" => u.read (J := Letter.Period.Separated.Quotient a.drift M) M π₀
local notation "B" => QuotientRing (Fin r) a.drift M

open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read)
open UniqueCFT.Rigidity.Arc (complexSeries)
open Letter.Period.Magnetic.Print (scaled)

theorem projected (w : Family) :
    π₀ (read a.drift M (Mark.moment u.form w)) = Mark.moment U w := by
  rw [u.lift.project (J := Letter.Period.Separated.Quotient a.drift M) M,Fields.read,Letter.Period.Magnetic.Short.Free.functional_word]
  rfl

variable [Fintype κ] {b : Mark.Book κ} {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → (MvPowerSeries (Fin r) ℝ))}
    {X : Family → (MvPowerSeries (Fin r) ℝ)} {β : ℝ} {x : Fin r → ℂ}
    {κ' : Type} [Fintype κ'] {F : Frame κ'} {b' : Mark.Book κ'}
    {D' : Module.End (MvPowerSeries (Fin r) ℝ) (κ' → (MvPowerSeries (Fin r) ℝ))} {Y : Family → (MvPowerSeries (Fin r) ℝ)}

theorem recover (hb : H.period = (width m : ℝ)) (hf : Fit H) (hp : b.Printed u.form D H X)
    (he : ∀ t, ray x (scaled H X β t) = ray 0 (scaled H X β t)) (w : Family) :
    ray x (Mark.moment u.form w) = ray 0 (Mark.moment u.form w) := by
  obtain ⟨f,hf'⟩ := factor x (F := a.drift) a.experiment.zero a.experiment.flat
  obtain ⟨g,hg'⟩ := factor 0 (F := a.drift) a.experiment.zero a.experiment.flat
  rw [← hf',← hg',projected]
  apply all_moments u 1 hb
  apply normalize (u.similarity (J := Letter.Period.Separated.Quotient a.drift 1) 1 (project a.drift 1) (u.projected 1))
  intro t ht
  rw [← projected, hf',hg']
  exact plain hf hp β he t ht

theorem reprint (hb : H.period = (width m : ℝ)) (hf : Fit H) (hp : b.Printed u.form D H X)
    (hq : b'.Printed u.form D' F Y) (hd : ∀ y, Mark.gram F u.form (D' y) = y)
    (he : ∀ t, PowerSeries.coeff 1 (Branch.line x (complexSeries (Fin r) (scaled H X β t))) = 0)
    (t : F.Tone) :
    PowerSeries.coeff 1 (Branch.line x (complexSeries (Fin r) (scaled F Y β t))) = 0 := by
  rw [← ray_eq]
  exact transfer hq hd (recover u hb hf hp (β := β) (fun i => (ray_eq x _).mpr (he i))) β t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect
