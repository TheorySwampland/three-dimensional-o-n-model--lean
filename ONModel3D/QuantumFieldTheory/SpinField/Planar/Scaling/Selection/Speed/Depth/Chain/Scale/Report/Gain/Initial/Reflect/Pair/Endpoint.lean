module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Lift.Hole
import Mathlib.Tactic.Linarith

/-! One previous-stage charge at each endpoint dominates the present pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Readout

open MeasureTheory Finset Reference Carrier
open NonGaussian Stress.Fixed Critical
open Recovery.Letter (Word Sensor)
open Recovery.Letter.Restart (Repeated)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Carrier.Spin (cellValue)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "moveBox" => StatisticalMechanics.move

variable {A : Type} [Fintype A] [MeasurableSpace A]
    {f g a : (Site → A) → ℝ} {r u l s t ℓ : ℕ} {x y z : Site}
    {ν : ProbabilityMeasure Ω} {P : Sensor A 0 ℓ} {p : Letters A}
    {κ δ H U V : ℝ}

/-- A local test together with a bound on the free charge of the
wall around its centre. The wall radius is measured in cells. -/
structure Charged (P : Sensor A 0 ℓ) (x : Site) (s : ℕ) (U : ℝ) (g : (Site → A) → ℝ) : Prop where
  inner : ∃ r < s, Reads (moveBox x (box r)) g
  cost : Wall.cost (width ℓ • x) (width ℓ*s) (cellValue P g) ≤ U

theorem Charged.pos (h : Charged P x s U g) : 0 < width ℓ*s := by
  obtain ⟨r,hr,_⟩ := h.inner
  exact Nat.mul_pos (width_pos _) (by omega)

theorem Charged.read (h : Charged P x s U g) : Reads (moveBox x (box s)) g := by
  obtain ⟨r,hr,hg⟩ := h.inner
  exact hg.extend (map_subset_map.mpr (Cut.box_subset hr.le))

theorem charged (hf : Reads (box r) f) (hr : r < s)
    (hc : Wall.cost 0 (width ℓ*s) (cellValue P f) ≤ U) : Charged P 0 s U f := by
  exact ⟨⟨r,hr,by rwa [Wall.zero_box]⟩,by rwa [smul_zero]⟩

variable [MeasurableSingletonClass A] [Nonempty A]

theorem Charged.localize (h : Charged P x s U g) :
    Wall.Local (width ℓ • x) (width ℓ*s) (cellValue P g) := by
  obtain ⟨r,hr,hg⟩ := h.inner
  exact hg.localize P (Lift.combine_le _ hr)

theorem Charged.nonneg (h : Charged P x s U g) : 0 ≤ U :=
  h.localize.cost_nonneg.trans h.cost

theorem charged_shift (hP : Repeated ℓ P.read) (hf : Reads (box r) f) (hr : r < s)
    (hc : Wall.cost 0 (width ℓ*s) (cellValue P f) ≤ U) (x : Site) :
    Charged P x s U (f ∘ Reference.shift x) :=
  ⟨⟨r,hr,hf.shift x⟩,(hf.charge_shift hP _ _).trans_le hc⟩

def paired (l : ℕ) (f : (Site → A) → ℝ) := f * (f ∘ Reference.shift (pole l))

/-- Two end tests from the previous stage dominate the present pair. -/
structure Endpoints (P : Sensor A 0 ℓ) (l s : ℕ) (U : ℝ) (f : (Site → A) → ℝ) : Prop where
  room : 64*(s+1) ≤ l
  read : Reads (box (4*l)) f
  old : ∃ g h, Charged P 0 s U g ∧ Charged P (pole l) s U h ∧ ∀ w, f w ≤ g w * h w

theorem endpoints (hP : Repeated ℓ P.read) (hf : Reads (box r) f) (hg : Reads (box u) g)
    (hfg : ∀ w, f w ≤ g w) (hr : r < l) (hu : u < s) (hl : 64*(s+1) ≤ l)
    (hc : Wall.cost 0 (width ℓ*s) (cellValue P g) ≤ U) :
    Endpoints P l s U (paired l f) := by
  refine ⟨hl,(hf.mul (hf.shift (pole l))).extend (union_subset (Cut.box_subset (by omega)) ?_),
    g,g ∘ Reference.shift (pole l),charged hg hu hc,charged_shift hP hg hu hc _,fun w => ?_⟩
  · apply inside_move
    rw [pole_norm]
    push_cast
    linarith only [(Nat.cast_lt.mpr hr : (r:ℝ) < l),Nat.cast_nonneg (α := ℝ) l]
  · exact mul_le_mul (hfg w) (hfg _) (hf.pos _) (hg.pos _)

omit [MeasurableSingletonClass A] [Nonempty A] in
theorem Endpoints.height (h : Endpoints P l s U f) : 0 < l := by
  have := h.room
  omega

end Readout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
