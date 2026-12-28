module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Links

/-!
# Removing the less positive of the two inner packets

For a neutral packet only the other replica remains, multiplied by
the ordinary Wick bound. A packet of negative charge is controlled
entirely by the crossing error. Both pay the same power of the
interior rate.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Filter NonGaussian QFTInfra.Foundation Scaling.Collision
open Scaling.Collision.Odd
open Scaling.Collision.Replica hiding price pack
open Scaling.Collision.Ring (Stack Zone Gauge factor link spinUnit)
open NonGaussian.Harmonic.Spatial (point)
open Free (Legs)
open Gate (pack)
open scoped Topology

def Removal (n d : ℕ) (P N : List Site) (δ u t E : ℝ) (F : Legs → Legs → ℝ) : Prop :=
  ∀ A B X Y : List Site,
    Close n δ u A B → Close n δ u X Y →
    A.length + X.length + P.length ≤ d → B.length + Y.length + N.length ≤ d →
    0 < Y.length → X.length ≤ Y.length →
    |F (back A ++ pack X) (back B ++ pack Y)| ≤
      (E * t^B.length +
        if X.length = Y.length then |F (pack A) (pack B)| * weight Y.length else 0) * t^Y.length

variable {ν : State} {z : UnitFn} {Γ : Gauge} {δ u ε L H C M T η : ℝ}
    {S : Stack} {d n : ℕ} {P N : List Site}

private theorem toll_eq {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 < t) (p s : ℝ) (m : ℕ) :
    p * s * t ^ (k-1) * t ^ m = p * (s / t) * t ^ m * t ^ k := by
  conv => rhs; rw [show t ^ k = t ^ (k - 1) * t by rw [← pow_succ, Nat.sub_add_cancel hk]]
  field_simp

theorem back_eq (S : Stack) (ν : State) (z : UnitFn) (n : ℕ) (Γ : Gauge) (L : ℝ)
    (P N A B : List Site) :
    foldedAt S ν z n Γ L P N (back A) (back B) =
      foldedAt S ν z n Γ L P N (pack A) (pack B) := by
  rw [← swap_pack,← swap_pack,folded_swap_at]

theorem removal (h : ReadyAt ν z Γ C M T η H ε S) (d : ℕ) (hL : H ≤ L)
    (hu : 0 < u) (hδ : δ ≤ ε) :
    ∀ᶠ n in Γ.net, ∀ {P N}, Target n H L d P N →
      Removal n d P N δ u (Γ.rate u) (price d T * (Γ.rate ε / Γ.rate u))
        (foldedAt S ν z n Γ L P N) := by
  filter_upwards [Budget.neutral h d hL hu, Budget.excess h d hL hu,
    Cluster.separated_link h.control hu] with n hn he hl P N ht A B X Y ha hx hp hq hy hr
  have hf := (ha.mono hδ).gate (hx.mono hδ)
  have hp' : (back A).length + X.length + P.length ≤ d := by simpa only [back,List.length_map] using hp
  have hq' : (back B).length + Y.length + N.length ≤ d := by simpa only [back,List.length_map] using hq
  have hu' := Γ.pos hu
  rcases hr.eq_or_lt with heq | hlt
  · have hg := (ha.mono hδ).gate (hx.mono hδ).rev
    have hb := hn ht hf hg hp' hq' heq
    rw [back_eq, show (back B).length = B.length by simp only [back,List.length_map],
      toll_eq hy hu'] at hb
    have hs := site_bound h.control.free hu heq
      (fun i hi j hj => hl i j (hx.cross i hi j hj))
    rw [ite_eq_left heq, add_mul]
    have hh := (abs_sub_abs_le_abs_sub _ _).trans hb
    rw [abs_mul] at hh
    refine (sub_le_iff_le_add.mp hh).trans (add_le_add le_rfl ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  · have hb := he ht hf hp' hq' hlt
    rw [show (back B).length = B.length by simp only [back,List.length_map],toll_eq hy hu'] at hb
    rw [ite_eq_right hlt.ne,add_zero]
    exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
