module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Read.Joint
import Mathlib.Tactic.Linarith

/-! # Using the same finite box for both readings -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light

open Filter MeasureTheory
open UniqueCFT.Entropy
open Plane (block block_disjoint layer sample data stage)

variable {l : Filter ℕ} {A C B : Patch} {K : ℝ}

def Fitted (l : Filter ℕ) (A C B : Patch) : Prop :=
  ∀ᶠ i in l, ∀ᶠ n in atTop,
    Disjoint (A i n) (C i n) ∧ Disjoint (A i n) (B i n) ∧
      A i n ⊆ layer n ∧ C i n ⊆ layer n ∧ B i n ⊆ layer n

theorem Patch.cost_of_disjoint (i n k : ℕ) (hd : Disjoint (A i n) (B i n)) :
    A.cost B (i,n,k) = Mutual.info (Mutual.finiteJoint (data (sample n))
      (block k (layer n)) (block_disjoint k hd)) := by
  let f := fun (T : Finset Sweep.Site) (h : Disjoint (A i n) T) =>
    Mutual.info (Mutual.finiteJoint (data (sample n)) (block k (layer n)) (block_disjoint k h))
  change f (B i n \ A i n) disjoint_sdiff_self_right = f (B i n) hd
  have he : B i n \ A i n = B i n := by ext; grind [Finset.disjoint_left]
  exact (show ∀ T (h : Disjoint (A i n) T), T = B i n → f T h = f (B i n) hd from
    fun _ _ h => by subst h; rfl) _ disjoint_sdiff_self_right he

theorem Fitted.approx (h : Fitted l A C B)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ᶠ n in atTop,
      reading (Plane.record n ∅) (A i n) (C i n) (B i n) ≤ K+ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ u in mesh l, A.cost B u - A.cost C u ≤ K+ε := by
  apply eventually_mesh.mpr
  filter_upwards [h,he _ (half_pos hε)] with i hi hi'
  filter_upwards [hi,hi'] with n hn hn'
  obtain ⟨hd,hd',ha,hc,hb⟩ := hn
  filter_upwards [(tendsto_read n (A i n) (C i n) (B i n)).eventually_lt_const
    (show reading (Plane.record n ∅) _ _ _ < K+ε from
      hn'.trans_lt (add_lt_add_right (half_lt_self hε) _))] with k hk
  rw [reading_eq n k hd hd' ha hc hb] at hk
  rw [Patch.cost_of_disjoint i n k hd',Patch.cost_of_disjoint i n k hd]
  exact hk.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light
end
