module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip.Boundary
import Mathlib.Tactic

/-! A one-coordinate section of the marked-path density. All comparisons take
place inside the cutoff, so the price test can be clamped off the support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip

open MeasureTheory ProbabilityTheory Filter Mesh
open scoped Topology

open Finset
variable {ι : Type} {m : ℕ} {Δ b K L A : ℝ}

variable {rev : Bool} {j : Fin m} {i : ι}
  {G M : Column m → ℝ} {H : State Unit → ℝ}

structure Slice (rev : Bool) (j : Fin m) (K L A : ℝ) (G M : Column m → ℝ)
    (H : State Unit → ℝ) : Prop where
  measG : Measurable G
  measM : Measurable M
  measH : Measurable H
  posG : ∀ w, maximum w () < K → 0 ≤ G w
  compare : ∀ w, maximum w () < K → ∀ w', maximum w' () < K → G w ≤ 2 * G w'
  score : ∀ w, maximum w () < K → |H (X w (Innovation.node rev j))| ≤ M w
  range : ∀ w, maximum w () < K → ∀ w', maximum w' () < K → M w ≤ A * M w'
  shift : ∀ᶠ r : ℝ in 𝓝 0, ∀ w, maximum w () < K →
    maximum (Innovation.shift rev j () r w) () < K →
    G (Innovation.shift rev j () r w) ≤ Real.exp (L*|r|) * G w

/-- Uniform upper and lower comparison to a constant on the active support. -/
def Comparable (K A C : ℝ) (f : Column m → ℝ) : Prop :=
  ∀ w, maximum w () < K → 0 ≤ f w ∧ f w ≤ C ∧ C ≤ A*f w

theorem exists_bound (hK : 0 < K) (f : Column m → ℝ)
    (hp : ∀ w, maximum w () < K → 0 ≤ f w)
    (hc : ∀ w, maximum w () < K → ∀ y, maximum y () < K → f w ≤ A * f y) :
    ∃ C : ℝ, 0 ≤ C ∧ Comparable K A C f := by
  let S := f '' {w | maximum w () < K}
  have hz : maximum (0 : Column m) () < K := by rwa [maximum_zero]
  have hu : f 0 ∈ S := ⟨0,hz,rfl⟩
  have hb : BddAbove S := by
    refine ⟨A * f 0, ?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact hc w hw 0 hz
  refine ⟨sSup S,(hp _ hz).trans (le_csSup hb hu),fun w hw =>
    ⟨hp _ hw,le_csSup hb (show f w ∈ S from ⟨w,hw,rfl⟩),csSup_le ⟨_,hu⟩ ?_⟩⟩
  rintro _ ⟨y,hy,rfl⟩
  exact hc y hy w hw

theorem Slice.bounds (a : Slice rev j K L A G M H) (hK : 0 < K) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ Comparable K 2 B G ∧ Comparable K A C M := by
  obtain ⟨B,hB,hb⟩ := exists_bound hK G a.posG a.compare
  obtain ⟨C,hC,hc⟩ := exists_bound hK M
    (fun w hw => (abs_nonneg _).trans (a.score w hw)) a.range
  exact ⟨B,C,hB,hC,hb,hc⟩

def clamp (C : ℝ) (H : State Unit → ℝ) (x : State Unit) :=
  max (-C) (min C (H x))

theorem measurable_clamp (C : ℝ) (hH : Measurable H) : Measurable (clamp C H) :=
  measurable_const.max (measurable_const.min hH)

theorem abs_clamp {C : ℝ} (hC : 0 ≤ C) (H : State Unit → ℝ) (x : State Unit) :
    |clamp C H x| ≤ C :=
  abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hC) (min_le_left _ _)⟩

theorem clamp_eq {C : ℝ} {x : State Unit} (h : |H x| ≤ C) :
    clamp C H x = H x := by
  rw [clamp,min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

theorem Slice.control (a : Slice rev j K L A G M H) (hK : 0 < K) {B : ℝ}
    (hB : 0 ≤ B) (hb : Comparable K 2 B G) :
    Innovation.Control rev j () L (fun w => χ K w () * G w) (fun w => B * F K w ()) :=
  Clip.control hK hB (fun w hw => ⟨(hb w hw).1,(hb w hw).2.1⟩) a.shift

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip
end
