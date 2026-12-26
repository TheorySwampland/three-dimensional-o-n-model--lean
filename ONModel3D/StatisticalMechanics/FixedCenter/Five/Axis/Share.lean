module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis.Model
import Mathlib.MeasureTheory.Constructions.Pi

/-! Resolve a unit four-spin into a uniform share and two angles. There are no
residual coordinates. The angles are indexed by two copies of the vertex set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis

open MeasureTheory LeeYang PhaseDiagram
open Moderate.Coupling
open scoped unitInterval

variable {V : Type}

def seed : Spin 4 := ⟨Length.pole 0, by rw [Metric.mem_sphere, dist_zero_right, Length.norm_pole]⟩

theorem share_eq_seed (τ : Spin 4) (p : I × Circle × Circle) :
    share axes (τ, p) = share axes (seed, p) := by
  apply Subtype.ext
  change deal 0 1 2 3 τ.val p = deal 0 1 2 3 seed.val p
  simp only [deal, total_eq, both_eq_one]
  ext k
  have hk : ∀ k : Fin (4 : ℕ+), k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases hk k with rfl | rfl | rfl | rfl <;>
    simp only [blend_a axes, blend_b axes, blend_c, blend_d axes]

/-- Restore both angular layers on a given table of shares. -/
def fill (q : V → I) (z : V ⊕ V → Circle) : V → Spin 4 :=
  mix axes (fun _ => seed, q, z ∘ Sum.inl, z ∘ Sum.inr)

theorem continuous_fill : Continuous (Function.uncurry (fill (V := V))) :=
  (continuous_mix axes).comp (by fun_prop)

theorem continuous_fill_at (q : V → I) : Continuous (fill q) :=
  continuous_fill.comp (continuous_const.prodMk continuous_id)

theorem mix_eq_fill (η : V → Spin 4) (q : V → I) (z : V ⊕ V → Circle) :
    mix axes (η, q, z ∘ Sum.inl, z ∘ Sum.inr) = fill q z :=
  funext fun i => share_eq_seed (η i) _

theorem integral_fill [Fintype V] {F : (V → Spin 4) → ℝ} (hF : Continuous F) :
    ∫ η, F η ∂prior V 4 = ∫ q : V → I, ∫ z, F (fill q z) ∂XY.product (V ⊕ V) := by
  have hp := measurePreserving_sumPiEquivProdPi (fun _ : V ⊕ V => XY.uniform)
  have h (η : V → Spin 4) (q : V → I) :
      (∫ z, F (mix axes (η,q,z)) ∂(XY.product V).prod (XY.product V)) =
        ∫ z, F (fill q z) ∂XY.product (V ⊕ V) := by
    refine (hp.integral_comp' (fun z => F (mix axes (η,q,z)))).symm.trans ?_
    exact integral_congr_ae (.of_forall fun z => congrArg F (mix_eq_fill η q z))
  rw [integral_mix axes hF]
  simp only [h, integral_const, probReal_univ, one_smul]

theorem left_fill (d : V → ℝ) (q : V → I) (z : V ⊕ V → Circle) :
    left d (fill q z) = Split.x d q := by
  funext i
  simp only [left, fill, mix, planar_share_first axes, both_eq_one, one_mul, Split.x]

theorem right_fill (d : V → ℝ) (q : V → I) (z : V ⊕ V → Circle) :
    right d (fill q z) = d - Split.x d q := by
  rw [right_eq_sub, left_fill]

theorem x_mem {d : V → ℝ} (hd : 0 ≤ d) (q : V → I) : Split.x d q ∈ Set.Icc 0 d := by
  rw [← left_fill d q 1]
  exact left_mem hd _

theorem x_unit {d : V → ℝ} (hd : d ∈ Set.Icc 0 1) (q : V → I) (i : V) :
    Split.x d q i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(x_mem hd.1 q).1 i, ((x_mem hd.1 q).2 i).trans (hd.2 i)⟩

theorem complement_unit {d : V → ℝ} (hd : d ∈ Set.Icc 0 1) (q : V → I) (i : V) :
    (d - Split.x d q) i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr ((x_mem hd.1 q).2 i), (sub_le_self _ ((x_mem hd.1 q).1 i)).trans (hd.2 i)⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis
end
