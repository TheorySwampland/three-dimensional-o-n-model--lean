module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Stream.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Arm

/-! The spherical column emitted at any intermediate cut and the
ordinary response it corrects stay paired at the terminal parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Calibration.High
open Critical
open Filter
open scoped Classical Topology Ring

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η θ : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {F : Frame κ} {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {C A : ℝ} {X : Supply κ Q Δ p d u η}
    {t : Grade.Sample l book θ C A Δ} {v : Table.Map X.F.Tone}

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open Registration
open Registration.Arm (Anchor)
open Atlas (Cell)
open Mixed (Graph)
open Footprint (realize)
open Network.Flow.Slot (Mass Local)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Network.Flow.Joint.Change (exterior)
open MarkStep.Top (Bonds)
open Finset

variable {M : Model F} {K τ H : ℝ} {s : Spacing} {n b m : ℕ}
    (h : Patch.Link M K τ s n b m)
    (x : Cell (n*b)) (r : Record X t v)

local notation "ε" => (1/((n*b:ℕ):ℝ))
local notation "σ" => (1/(n:ℝ))
local notation "z₀" => Anchor.cell x
local notation "E" => Mass X.F u
local notation "B" => F.ratio.val
local notation "R" => exterior X.F X.h X.o v

open Acceleration

local notation "z₁" => Cell.parent h.pos x
local notation "q₀" => Band.shift K z₁ x
local notation "ρ₁" => h.scale.pitch h.geometry

include r in
theorem emission (hK : 24 ≤ K) {i j : ℕ} (hij : i+1+j=m) (y : κ → ℝ) :
    Paired M X.m.a t.δ η z₁ ρ₁ (Shift.move q₀ (Unroll.direct X j (X.c.column η y)))
      (Unroll.written h t z₀ i j y) := by
  rw [column X.c r.ends X.m.a η y,Unroll.written]
  simp only [map_sum,map_smul]
  refine Paired.sum _ fun k _ => Paired.smul _ (Paired.sum _ fun l _ => ?_)
  rw [mul_smul,← template_ratio]
  refine Paired.smul _ ?_
  have hh := output_atom h x X r.ratio hK hij (δ := t.δ) (label X.c r.ends l)
    ((F.ends.inner l).at s Frame.unit) (pattern_bond _ (tiny_le h.ready))
    (template_word h x (by omega) l)
  rw [pattern_image] at hh
  exact hh

include r in
theorem column_pair (hK : 24 ≤ K) (hτ : τ = X.m.a*X.F.ratio.val^3)
    {i j : ℕ} (hij : i+1+j=m) (y : κ → ℝ) :
    Paired M X.m.a t.δ η z₁ ρ₁ (Shift.move q₀ (Unroll.direct X j (X.c.column η y)))
      (Unroll.template X (h.emit x t.δ) j y) := by
  rw [Unroll.template,_root_.smul_apply,← hτ,Unroll.write_normal h t x i j hij]
  exact emission h x r hK hij y

include r in
theorem stage_pair (hK : 24 ≤ K) (hτ : τ = X.m.a*X.F.ratio.val^3)
    {y : Mass X.F u} {Y : N Graph}
    (hp : Paired M X.m.a t.δ η x (Unroll.pitch h 0) y Y)
    (b₀ : Slot.Line (κ → ℝ)) :
    Paired M X.m.a t.δ η z₁ ρ₁ (Stream.localMap X q₀ v m (y,b₀))
      (Stream.emit X (h.emit x t.δ) v m (y,b₀) + h.climb x Y) := by
  change Paired _ _ _ _ _ _ (Shift.move q₀
      (X.arc (m+1) v y + Stream.arc X (m+1) v b₀)) _
  rw [Unroll.ordinary,Unroll.emit,map_add,map_sum,add_comm _ (h.climb x Y)]
  refine (direct_pair h x X r.ratio hK hp).add (Paired.sum _ fun i hi => ?_)
  exact column_pair h x r hK hτ (i := i) (j := m-1-i) (by rw [mem_range] at hi; omega) _

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
