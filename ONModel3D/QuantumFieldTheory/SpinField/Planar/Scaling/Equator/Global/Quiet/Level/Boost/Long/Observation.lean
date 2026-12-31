module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Relay
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The observation is open in the ambient Euclidean space, not
only on the unit sphere. Its trace in the physical chart is the
new part of the graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long

open Real Metric Set Biarc Pivot

variable {c a s w p m r l : ℝ} {z : ℂ} {y : Space} {U : Set ℂ}

def spot (r p w : ℝ) := {y : Space | 1/4 < y 1 ∧ |run r y| < 2*p ∧ |y 2| < 2*w ∧
  |‖y‖-1| < w}

def extend (U : Set ℂ) := (stereo '' (Uᶜ ∩ closedBall 0 20))ᶜ

theorem spot_open (r p w : ℝ) : IsOpen (spot r p w) := by
  have h (i : Fin 3) : Continuous (fun y : Space => y i) := PiLp.continuous_apply 2 _ i
  exact (isOpen_lt continuous_const (h 1)).inter
    ((isOpen_lt (((h 0).neg.sub (continuous_const.mul (h 1))).abs) continuous_const).inter
      ((isOpen_lt (h 2).abs continuous_const).inter
        (isOpen_lt (continuous_norm.sub continuous_const).abs continuous_const)))

theorem extend_open (hu : IsOpen U) : IsOpen (extend U) :=
  ((isCompact_closedBall (0:ℂ) 20).of_isClosed_subset (hu.isClosed_compl.inter isClosed_closedBall) inter_subset_right).image
    stereo_continuous |>.isClosed.isOpen_compl

theorem extend_eq (h : stereo '' U ⊆ spot r p w) :
    stereo ⁻¹' (spot r p w ∩ extend U) = U := by
  ext z
  constructor
  · intro hz
    by_contra hn
    exact hz.2 ⟨z,⟨hn,mem_closedBall_zero_iff.mpr (stereo_large hz.1.1)⟩,rfl⟩
  intro hz
  refine ⟨h (mem_image_of_mem stereo hz),?_⟩
  rintro ⟨x,hx,he⟩
  exact hx.1 (stereo_injective he ▸ hz)

theorem coord (hy : ‖y‖ = 1) (i : Fin 3) : |y i| ≤ 1 := (component _ _).trans_eq hy

theorem Size.observe (h : Size c a s w p m) (l r : ℝ) :
    stereo '' ((profile l (r+p) w m ∩ room c a s) \ closure (profile l r w m)) ⊆ spot r p w := by
  rintro _ ⟨z,hz,rfl⟩
  have hu := (h.window hz.1.2).2.2
  obtain ⟨hy,ht,hh⟩ := tip h.rising h.slope
    (show stereo z ∈ (patch l (r+p) w m).below from hz.1.1)
    (fun hh => hz.2 (subset_closure hh))
  have hx : stereo z 1 ≤ 1 := (le_abs_self _).trans (coord (stereo_unit z) 1)
  refine ⟨hu,?_,?_,?_⟩
  · linarith only [hh,mul_le_mul_of_nonneg_left hx h.small.le,h.small]
  · rw [abs_of_nonneg hy]
    linarith only [ht,mul_le_mul_of_nonneg_left hx h.thickness.le,h.thickness]
  rw [stereo_unit,sub_self,abs_zero]
  exact h.thickness

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long
end
