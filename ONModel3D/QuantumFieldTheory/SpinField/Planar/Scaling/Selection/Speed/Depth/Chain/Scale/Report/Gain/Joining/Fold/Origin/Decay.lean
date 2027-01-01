module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Image

/-! The stationary tangent inherits an exponential conditional projection tail from the actual jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin

open Filter Finset Reference Critical NonGaussian
open Letter.Packet.Field (Model)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Chain.Scale.Report.Gain.Carrier.Contact (Follows Words model_positive follows_word)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Reading (positive Hilbert)
open Actual
open scoped Classical Topology RealInnerProductSpace

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {ν : Collision.State} {L : LatticeFamily} {p : RealTest}
    (z : Stationary v) (hν : IsFreeBoundaryState betaChi ν)
    (hL : IsRawField L) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν L p)
    {g : Filter ℕ} {w : ℕ → ℝ} {Z : ℕ → Letters A} {κ : ℝ} {hκ : 0 < κ}
    {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S : ℕ → ℕ} {χ : ∀ s, ℕ → Modes v → Reverse.Row A (S s)}
    (P : Potential.Profile v g w Z z.coordinates.detector hκ r f S χ)

local notation "B" => z.setup.orthonormalBasis

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000



open Chain.Scale.Report.Gain.Carrier (Decays canon)
open Chain.Scale.Report.Gain.Carrier.Contact (canon_limit prefix_error)

include hν hL hp hQ P

theorem decay [g.NeBot] (y : Fin z.rank → ℝ) :
    ∃ d > (0:ℝ), ∃ C > (0:ℝ), Decays v.q 2 d C
      (canon (model_positive v) (z.setup.potential y).val) := by
  let U := Ultrafilter.of g
  have hU : (U : Filter ℕ) ≤ g := Ultrafilter.of_le _
  have hf := field z hν hL hp hQ P hU y
  have hw : Words U (fun s => P.q s (P.R s)) v.q := by
    let _ := P.W.finite
    intro T b
    have ht := (Jet.words P.geometry P.W.matching.words 0 T b).mono_left hU
    rwa [show Cylinder.index P.R 0 = P.R from funext (Cylinder.index_zero P.R)] at ht
  have he := P.series.axis hU ((B).toBasis.equivFunL.symm y)
  obtain ⟨d,hd,h⟩ := he.forward 0 2 le_rfl
  obtain ⟨C,hC,hb⟩ := h 1 one_pos
  refine ⟨d/2,half_pos hd,Source.factor d*C,mul_pos (Source.factor_pos hd) hC,
    canon_limit (fun s => Meet.Reading.positive (P.lower s (P.R s)) hκ) (model_positive v)
      hw hf (by decide) ?_⟩
  filter_upwards [hb] with s hs
  have ht := hs (P.R s) (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  simp only [sub_self,Meet.Green.discount,Int.natAbs_zero,Nat.cast_zero,mul_zero,Real.exp_zero,
    mul_one] at ht
  exact (ht.canonical _ (by decide) hd).mono (by decide) le_rfl le_rfl

theorem projection [g.NeBot] (y : Fin z.rank → ℝ) :
    ∃ d > (0:ℝ), ∃ C > (0:ℝ), ∀ n : ℕ,
      ‖(z.setup.potential y).val - (Hilbert.sample v.q (model_positive v)).localize
        (box n) (z.setup.potential y).val‖ ≤ C*Real.exp (-(d*(n+1:ℕ))) := by
  obtain ⟨d,hd,C,hC,h⟩ := decay z hν hL hp hQ P y
  exact ⟨d,hd,C,hC,prefix_error _ hd h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin
end
