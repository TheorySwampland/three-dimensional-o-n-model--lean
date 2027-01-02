module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Raw.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Probe.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Probe.Mirror

/-! Pass the fixed exterior through either orientation of the actual pressure point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Probe

open Network Network.Flow
open Registration
open Atlas (Cell)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Critical (Spacing)
open scoped Classical Ring

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {F : Frame κ} {M : Model F} {K τ H : ℝ} {s : Spacing} {n b m : ℕ}
    {X : Supply κ Q Δ p d u η}
    (h : Patch.Link M K τ s n b m)
    (q : ∀ x : Cell (n*b), Patch.Station M Cell.center x H)
    {v : Table.Map X.F.Tone}

local notation "W" => Carrier.Common (Mass X.F u)
local notation "U" => low Q Δ p
local notation "E" => Mass X.F u
local notation "ε" => (1/((n*b:ℕ):ℝ))
local notation "σ" => (1/(n:ℝ))

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {C A : ℝ} {θ : Wide} {t : Grade.Raw l book θ C A Δ}
    (r : Coupling.Raw.Record X t v)
    (S : low Q Δ p →L[ℝ] Mass X.F u) (P : Finset (Cell (n*b)) → N Graph →L[ℝ] low Q Δ p)
    (P' : Finset (Cell n) → N Graph →L[ℝ] low Q Δ p)
    (x : Cell (n*b)) {y : Carrier.Common (Mass X.F u)}
    (hτ : τ = X.m.a*X.F.ratio.val^3)

local notation "ρ₀" => Unroll.pitch h 0
local notation "ρ₁" => h.scale.pitch h.geometry
local notation "parent" => Cell.parent h.pos x

open Calibration.Symmetry.Cube (Coherent)
open Registration.Arm (Anchor)

variable {w : Atlas.Space} {Z : Mark.Space ℝ →ₗ[ℝ] ℝ} {L T : Table.Map Graph}
    (hq : ∀ i, (q i).read = fun g => g.value (Anchor.cell i).pole book t.L t.D F)
    (hd : ∀ u, (X.gram v)⁻¹ʳ u = t.D u)

include r hτ hq hd in
theorem local_read (ho : Unroll.Probe.Admissible M t n x.center w Z) (a : Unroll.Probe.Reads M t x w Z L T)
    (hy : Linked M X.m.a t.δ η ρ₀ x y) :
    N.eval _ (Carrier.total y) L =
      N.eval _ (Carrier.total (stepAt X h q v t.δ x y)) T := by
  rw [total_step]
  exact identity h x r (q x) (hq x) ho a hτ hd hy.1 y.2 hy.total

include r hτ hq hd in
theorem point_read (hc : Coherent book) (ho : Unroll.Probe.Admissible M t n x.center w Z)
    (a : Unroll.Probe.Reads M t x w Z L T) (hy : y ∈ compatible M X.m.a t.δ η ρ₀ S P {x}) :
    N.eval _ (Carrier.total y) L =
      N.eval _ (Carrier.total (point X h q v t.δ S P P' x y)) T := by
  have ht := linked S P hy
  rw [point_total]
  by_cases hx : x.center ∈ Atlas.half
  · have he : Orientation.choose x = x := ite_eq_left hx
    rw [he] at ht
    have hr := local_read h q r x hτ hq hd ho a ht
    rw [toFace_total,Reflected.side,ite_eq_left hx] at hr
    rw [he,Reflected.side,ite_eq_left hx]
    exact hr
  have he : Orientation.choose x = x.mirror := ite_eq_right hx
  rw [he] at ht
  obtain ⟨_,hm,ha⟩ := Unroll.Probe.mirror t x w Z r.measured hc ho a
  have hr := local_read h q r x.mirror hτ hq hd hm ha ht
  rw [toFace_total,Unroll.eval_reversed,Unroll.eval_reversed,Reflected.side,ite_eq_right hx] at hr
  rw [he,Reflected.side,ite_eq_right hx]
  exact (congrArg (fun z => N.eval _ z L) (Reflected.twice (Carrier.total y))).symm.trans hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Probe
end
