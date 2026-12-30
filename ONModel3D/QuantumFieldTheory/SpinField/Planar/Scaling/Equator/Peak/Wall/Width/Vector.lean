module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Signed
import Mathlib.Tactic.FieldSimp

/-! Every signed reading with a fixed wall price has a radial vector
of bounded norm. The dilated conjugate heat of this vector reads all
later planes, including lattice heights with a vanishing relative error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width

open Filter Set Stress.Fixed
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Mixing (Priced factor factor_pos)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Exclusion.Delete.Exterior (System)
open Thermal.Dose.Transport.Physical (Heats radial)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open scoped Topology

variable {ι : Type*} {u : Ultrafilter ι} {P : Fiber} [CompleteSpace P.E]
    {C : Frame P (u : Filter ι)} {S : Thermal.Exclusion.Delete.Exterior.Motion P}
    {N r : ι → ℕ} {k : ℕ} {X : ι → Observable} {a b t A U : ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {j : P.E → H} {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}

theorem output_propagate (h : Heats J l p) (ha : 0 < a) (hat : a ≤ t) (x : H) :
    p (t-a) (output J l p a x) = output J l p t (radial J l p (a/t) x) := by
  have ht := ha.trans_le hat
  have hr : a/t ∈ Ioc (0:ℝ) 1 := ⟨div_pos ha ht,div_le_one_of_le₀ hat ht.le⟩
  have he := h.propagate hr ht x
  rw [div_mul_cancel₀ _ ht.ne',show t*(1-a/t) = t-a by field_simp] at he
  exact he

/-- A single priced family gives a vector with all of its later readings. -/
theorem Evolution.vector (he : Evolution C S N j J l p) (hs : System C S N k A)
    (ht : Current.BoundedTwist) (hn : Tendsto N u atTop) (hb : 0 < b)
    (hr : Tendsto (fun i => (r i:ℝ)/N i) u (𝓝 b)) (hu : 0 < U) (hx : Priced ↑u r X U) :
    ∃ x : H, ‖x‖ ≤ A*U ∧ ∀ t ≥ factor k*b,
      Reading C N j X t (output J l p t (radial J l p (factor k*b/t) x)) := by
  obtain ⟨x,hx',hread⟩ := strong_factor hs ht hn hb hr hu hx
  have hu' : 0 < factor k*b := mul_pos (factor_pos _) hb
  have h₀ : b < factor k*b := lt_mul_of_one_lt_left hb
    (lt_trans (by norm_num : (1:ℝ) < 8) hs.separated)
  have hbase : Reading C N j X (factor k*b) (output J l p (factor k*b) (j x)) :=
    ⟨_,he.terminal _ _,hread⟩
  refine ⟨j x,(he.norm x).trans_le hx',fun t ht' => ?_⟩
  rw [← output_propagate he.heats hu' ht']
  exact hbase.later he hn hr hx h₀ hu' ht'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width
