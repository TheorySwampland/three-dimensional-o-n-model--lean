module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Emission
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Tight

/-! The physical point operator carries the compatible subspace to
the compatible parent subspace. Its entire output still tests inside
the smaller cap about the original child. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Network Network.Flow
open Registration
open Atlas (Cell)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Critical (Spacing)
open scoped Classical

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
    {C A : ℝ} {θ : Wide} {t : Grade.Sample l book θ C A Δ}
    (r : Record X t v)
    (S : low Q Δ p →L[ℝ] Mass X.F u) (P : Finset (Cell (n*b)) → N Graph →L[ℝ] low Q Δ p)
    (P' : Finset (Cell n) → N Graph →L[ℝ] low Q Δ p)
    (x : Cell (n*b)) {y : Carrier.Common (Mass X.F u)}
    (hτ : τ = X.m.a*X.F.ratio.val^3)

local notation "ρ₀" => Unroll.pitch h 0
local notation "ρ₁" => h.scale.pitch h.geometry
local notation "parent" => Cell.parent h.pos x

include r hτ in
theorem step_linked (hK : 24 ≤ K) (hy : Linked M X.m.a t.δ η ρ₀ x y) :
    Linked M X.m.a t.δ η ρ₁ parent (stepAt X h q v t.δ x y) := by
  refine ⟨stage_pair h x r hK hτ hy.1 (h.scan x (q x) t.δ y.2),?_⟩
  exact Unroll.Focus.parent h (Unroll.focus_climb h x hy.2)

include hτ in
theorem step_focus (hy : Linked M X.m.a t.δ η ρ₀ x y) :
    Unroll.Focus M n x.center (Carrier.total (stepAt X h q v t.δ x y)) := by
  rw [total_step]
  exact (Unroll.focus_emit h t x X v hτ _ _).add (Unroll.focus_climb h x hy.total)

include r hτ in
theorem point_mem (hK : 24 ≤ K) (hy : y ∈ compatible M X.m.a t.δ η ρ₀ S P {x}) :
    point X h q v t.δ S P P' x y ∈ compatible M X.m.a t.δ η ρ₁ S P' {parent} := by
  rw [point_apply]
  refine from_linked S P' ?_
  rw [Reflected.choose_parent]
  exact step_linked h q r (Orientation.choose x) hτ hK (linked S P hy)

include hτ in
theorem point_focus (hy : y ∈ compatible M X.m.a t.δ η ρ₀ S P {x}) :
    Unroll.Focus M n x.center (Carrier.total (point X h q v t.δ S P P' x y)) := by
  rw [point_total]
  have ht := step_focus (v := v) h q (Orientation.choose x) hτ (linked S P hy)
  unfold Reflected.side Orientation.choose at *
  split
  · rename_i hx
    rw [ite_eq_left hx] at ht
    exact ht
  rename_i hx
  rw [ite_eq_right hx] at ht
  have he := ht.mirror
  rw [Cell.center_mirror,Atlas.flip_twice] at he
  exact he

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
