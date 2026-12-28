module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Detect

/-! The quarter-averaged source inherits the same normalized ground
wave, so the moving-inspection estimate also applies to that exact
source with its averaged cut bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber)
open Detection.Positive (Family sample)
open Detection.Positive.Axial (shifted)
open Detection.Positive.Cross (Frame)
open Detection.Mixing (borel Priced Tested Projection)
open ContinuousLinearMap (adjoint)
open scoped InnerProductSpace

variable {ι : Type*} {u : Ultrafilter ι} {l : Filter ι} {N : ι → ℕ} {P : Fiber}
    {K : Family N Detection.Positive.Axial.width}
    {d b B y s : ℝ} {ξ : ℝ → P.E} {T : ℝ → P.E →L[ℝ] P.E}
open Detection.Mixing (spin Action PositivePlane Order SimpleBottom Observed averaged)
open Detection.Positive.Cross (wave inner_move)

variable {C : Frame P l} {χ : P.Charge} {v : P.E} {Q : ℝ × ℕ × ι → Wall.Pair}
    {U : P.E →L[ℝ] P.E}
open Detection.Mixing (Transport Doubling RegularHeat pull Advances Local distance factor factor_pos)
variable [CompleteSpace P.E] {S : Motion P} {J : ℕ} {ψ : P.Charge} {p r : ι → ℕ}

theorem System.inspect [l.NeBot] (h : System C S N J B)
    (ht : Current.BoundedTwist) (hn : Tendsto N l atTop)
    (hh : RegularHeat P) (hc : S.Charge χ ψ) (hd : 0 ≤ P.bottom χ)
    (ho : Order P χ) (hs : SimpleBottom P χ)
    (hf : S.Forward (P.bottom χ) (P.ground χ))
    (hk : PointField C (S.orbit (P.bottom χ) (P.ground χ)) (P.bottom χ) K)
    (hr : Detection.Positive.Represents l atTop Detection.Positive.Axial.width
      (P.bottom χ) (sample K) Q)
    (hrot : ∀ t > (0:ℝ), Tendsto (fun i => dist
      (spin (C.lift i (S.orbit (P.bottom χ) (P.ground χ) t)))
      (C.lift i (S.orbit (P.bottom χ) (P.ground χ) t))) l (𝓝 0))
    {A : ℝ} (ha : SourceBounds (limits l atTop) (fun z => N z.2.2)
      (fun z => averaged (Q z)) (P.bottom χ) A) :
    ∃ α D : ℝ, P.bottom χ < α ∧ α ≤ P.bottom χ + 1 ∧ 0 < D ∧
      Detection.Decay (limits l atTop) (fun z => N z.2.2)
        (fun z => averaged (Q z)) α (P.bottom χ) D :=
  h.detect ht hn hh hc hd ho hs hf ((hk.source hr).averaged hrot) ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
