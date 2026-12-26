module

public import ONModel3D.StatisticalMechanics.Cylinder.Rotor.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Polar
import Mathlib.Tactic

/-! Product coordinates parallel and perpendicular to the zeroth axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart

open MeasureTheory Set Filter Rotor
open scoped Pointwise ENNReal Topology

variable {N L : ℕ+}

local instance (N : ℕ+) : Unique {i : Fin N // ¬0 < i} where
  default := ⟨0, lt_irrefl _⟩
  uniq i := Subtype.ext (le_antisymm (le_of_not_gt i.property) (Fin.zero_le _))

theorem card_axis (N : ℕ+) : Fintype.card (Axis N) = N.val - 1 := by
  have h := Fintype.card_subtype_compl (fun i : Fin N => 0 < i)
  rw [Fintype.card_unique, Fintype.card_fin] at h
  unfold Axis
  omega

theorem finrank_field (N : ℕ+) : Module.finrank ℝ (Field N) = N.val - 1 :=
  (Module.finrank_pi _).trans (card_axis N)

def split (x : SpinSpace N) : Field N × ℝ := (fun i => x i, x 0)

def pack (p : Field N × ℝ) : SpinSpace N :=
  WithLp.toLp 2 fun i => if h : 0 < i then p.1 ⟨i, h⟩ else p.2

theorem pack_zero (y : Field N) (r : ℝ) : pack (y, r) 0 = r := by simp [pack]

theorem pack_axis (y : Field N) (r : ℝ) (j : Axis N) : pack (y, r) j = y j := by
  simp [pack, j.property]

theorem pack_split (x : SpinSpace N) : pack (split x) = x := by
  apply PiLp.ext
  intro i
  rcases (Fin.zero_le i).eq_or_lt with h | h
  · subst i
    exact pack_zero _ _
  exact pack_axis _ _ ⟨i, h⟩

theorem split_preserving (N : ℕ+) : MeasurePreserving (split (N := N)) := by
  let h := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin N => ℝ) (fun i => 0 < i)
  let g := volume_preserving_piUnique (fun _ : {i : Fin N // ¬0 < i} => ℝ)
  exact ((MeasurePreserving.id (volume : Measure (Field N))).prod g).comp
    (h.comp (PiLp.volume_preserving_ofLp (Fin N)))

theorem continuous_pack (N : ℕ+) : Continuous (pack (N := N)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  by_cases h : 0 < i
  · simp only [dite_eq_left h]
    fun_prop
  simp only [dite_eq_right h]
  exact continuous_snd

theorem pack_preserving (N : ℕ+) : MeasurePreserving (pack (N := N)) := by
  refine ⟨(continuous_pack N).measurable, ?_⟩
  rw [← (split_preserving N).map_eq, Measure.map_map (continuous_pack N).measurable
    (split_preserving N).measurable, show pack ∘ split = (id : SpinSpace N → _) from funext pack_split,
    Measure.map_id]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart
end
