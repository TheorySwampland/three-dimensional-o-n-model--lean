module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip.Estimate
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip.Splice
import Mathlib.Tactic

/-! A local representation of a density, count and test on every active column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip

open MeasureTheory ProbabilityTheory Filter Mesh
open scoped Topology

open Finset
variable {ι : Type} {m : ℕ} {Δ b K L A : ℝ}
variable [DecidableEq ι] {rev : Bool} {j : Fin m} {i : ι}
  {D M H : Sample m ι → ℝ} {W : Sample m ι}

/-- Fix all the columns other than `i`. Only the values of the two tests on
the support of the density need to be represented by a one-coordinate slice. -/
def Local (rev : Bool) (j : Fin m) (i : ι) (K L A : ℝ) (D M H : Sample m ι → ℝ)
    (W : Sample m ι) : Prop :=
  ∃ G M' H', Slice rev j K L A G M' H' ∧
    ∀ w, D (splice W i w) = χ K w () * G w ∧ (D (splice W i w) ≠ 0 →
      M (splice W i w) = M' w ∧ H (splice W i w) = H' (X w (Innovation.node rev j)))

theorem Local.zero (hz : ∀ w, D (splice W i w) = 0) : Local rev j i K L A D M H W := by
  refine ⟨0,0,0,⟨measurable_const,measurable_const,measurable_const,?_,?_,?_,?_,?_⟩,?_⟩
  · simp
  · simp
  · simp
  · simp
  · exact Eventually.of_forall (by simp)
  · simp [hz]

theorem Local.of_splice {G : Column m → ℝ} {f : State Unit → ℝ}
    (a : Slice rev j K L A G (fun w => M (splice W i w)) f)
    (hd : ∀ w, D (splice W i w) = χ K w () * G w)
    (hh : ∀ w, H (splice W i w) = f (X w (Innovation.node rev j))) :
    Local rev j i K L A D M H W :=
  ⟨_,_,_,a,fun w => ⟨hd w,fun _ => ⟨rfl,hh w⟩⟩⟩

theorem Local.of_node {G : Sample m ι → ℝ} {f : State ι → ℝ}
    (a : Slice rev j K L A (fun w => G (splice W i w)) (fun w => M (splice W i w))
      (fun x => f (Function.update (X W (Innovation.node rev j)) i (x ())))) :
    Local rev j i K L A (fun V => χ K V i * G V) M
      (fun V => f (X V (Innovation.node rev j))) W :=
  Local.of_splice a (fun w => by rw [χ_splice]) (fun w => by rw [X_splice])

theorem Local.bound
    (a : Local rev j i K L A D M H W)
    (hΔ : 0 < Δ) (hb : 0 < b) (hm : (m:ℝ)*Δ ≤ b) (hK : 0 < K) (hA : 0 ≤ A)
    (hκ : 1/2 ≤ κ m Δ K) :
    |∫ w, H (splice W i w) * D (splice W i w) *
      innovation rev j (splice W i w) i ∂law m Unit Δ| ≤
      Δ * (L * (∫ w, |H (splice W i w)| * D (splice W i w) ∂law m Unit Δ) +
        (16*A*Real.exp (-(K^2/(32*b)))/K) *
          ∫ w, M (splice W i w) * D (splice W i w) ∂law m Unit Δ) := by
  obtain ⟨G,M',H',hs,h⟩ := a
  have he (w) :
      H (splice W i w) * D (splice W i w) = H' (X w (Innovation.node rev j)) * (χ K w () * G w) ∧
      |H (splice W i w)| * D (splice W i w) = |H' (X w (Innovation.node rev j))| * (χ K w () * G w) ∧
      M (splice W i w) * D (splice W i w) = M' w * (χ K w () * G w) := by
    rw [← (h w).1]
    by_cases hz : D (splice W i w) = 0
    · simp [hz]
    rw [((h w).2 hz).1, ((h w).2 hz).2]
    exact ⟨rfl,rfl,rfl⟩
  simp only [(he _).1,(he _).2.1,(he _).2.2,innovation_splice]
  exact hs.bound hΔ hb hm hK hA hκ

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip
end
