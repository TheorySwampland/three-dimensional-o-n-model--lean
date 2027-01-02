module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Raw.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Raw.Exterior

/-! Pull both tests from the same world-wide table and the same exterior.
On each physical input the point operator therefore preserves every mixed
graph reading required by the layer exchange. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading

open Finset Network.Flow
open Atlas (Cell)
open Spherical.Projection
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Registration
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {n b m d : ℕ} {g O : Graph}
    {x : Cell (n*b)} {t : Finset (Cell (n*b))}

local notation "σ" => (1/((n*b:ℕ):ℝ))
local notation "ρ" => (1/(n:ℝ))
local notation "r₀" => (1/(m:ℝ))

set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 100000
open Network
open Pressure.Convolution (lift read project Symmetric)
open Pressure.Convolution.Raw (Priced)
open Mixed.Magnetic.Raw (globalAt)
variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {η : Wide} {C A Δ B : ℝ} {p : Grade.Raw l book η C A Δ}
    (w : Window M m n b)
    (h : Priced p M (Cell.center (n := m)) (1/(m:ℝ)) univ B)
    (ht : Symmetric M (1/(m:ℝ)) h.table)
local notation "φ" => read M (r₀) h.table ht
local notation "Ω" => project M (r₀) (M.raw (r₀) O)

namespace Window

variable (hn : 0 < n) (hO : near M n t O) (hf : Far M n x t)

include w hn hO hf in
theorem joint {s : ℝ} (hs : 0 < s) (hg : near M n {x} g) :
    (φ) (lift M hs (r₀) (M.raw s g) * (Ω)) = globalAt p M (Patch.union g O) := by
  rw [Convolution.lift_raw_eq,← Convolution.project_product,
    Convolution.combine_raw,Convolution.read_project]
  exact h.actual (w.union hn hg hO hf)

include w hn hO hf in
theorem measured (hb : 0 < n*b)
    (y z : N Graph) (hy : ∀ {L R : Table.Map Graph}, Unroll.Remote M n x.center O →
      Unroll.Raw.Reads M p x O L R → N.eval _ y L = N.eval _ z R) :
    (φ) (lift M (step_pos hb) (r₀) y * (Ω)) =
      (φ) (lift M (step_pos hn) (r₀) z * (Ω)) := by
  obtain ⟨L,hL⟩ := Convolution.lift_tested M (step_pos hb) (r₀) h.table ht (Ω)
  obtain ⟨R,hR⟩ := Convolution.lift_tested M (step_pos hn) (r₀) h.table ht (Ω)
  refine (hL y).trans (Eq.trans ?_ (hR z).symm)
  refine hy (L := L) (R := R) (w.exterior hn hO hf) ⟨?_,?_⟩
  · intro g hg
    exact (hL _).symm.trans (w.joint h ht hn hO hf (step_pos hb) (tighter hn w.scale hg))
  intro g hg
  exact (hR _).symm.trans (w.joint h ht hn hO hf (step_pos hn) (tight hg))

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading
end
