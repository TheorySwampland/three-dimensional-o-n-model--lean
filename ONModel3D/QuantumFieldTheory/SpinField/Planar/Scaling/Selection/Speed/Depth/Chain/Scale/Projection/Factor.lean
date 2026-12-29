module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Noise.Actual
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Geometry

/-! Forcing one child letter leaves a conditional output factor
supported outside that child. Averaging the forced factors against
the original row recovers the actual coarse probability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection

open Recovery.Layer.Band.Tree (one child)
open Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (tile tile_disjoint)
open UniqueCFT.Report (Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {A : Type} [Fintype A] {l m : ℕ}

def factor (K : Site → Word A m → Law A) (P : Sensor A 0 l)
    (j : ↥(box m)) (b a : A) (σ : Ω) : ℝ :=
  (Law.array (Noise.laws P m 0 σ)).mean (fun y => (K 0 (Function.update y j b)).mass a)

theorem factor_continuous (K : Site → Word A m → Law A) {P : Sensor A 0 l}
    (hp : ∀ i a, Continuous (fun σ => (P.read σ i).mass a))
    (j : ↥(box m)) (b a : A) : Continuous (factor K P j b a) := by
  exact continuous_finsetSum _ fun y _ =>
    (continuous_finsetProd _ fun i _ => hp (child m 0 i) (y i)).mul continuous_const

theorem factor_outside (K : Site → Word A m → Law A) (P : Sensor A 0 l)
    (j : ↥(box m)) (b a : A) :
    DependsOn (factor K P j b a) (tile 0 l j.val : Set Site)ᶜ := by
  intro σ τ hστ
  have hlaws (ω : Ω) (i : ↥(box m)) : Noise.laws P m 0 ω i = P.read ω i.val := by
    simp only [Noise.laws,child,smul_zero,zero_add]
  have he {i : ↥(box m)} (hi : i ≠ j) : P.read σ i.val = P.read τ i.val := by
    have hne : i.val ≠ j.val := fun h => hi (Subtype.ext h)
    ext d
    apply P.support i.val d
    intro x hx
    exact hστ x (fun hj => Finset.disjoint_left.mp (tile_disjoint 0 l hne) hx hj)
  have hrow : Function.update (Noise.laws P m 0 σ) j (Noise.laws P m 0 τ j) =
      Noise.laws P m 0 τ := by
    funext i
    by_cases hi : i = j
    · subst i
      rw [Function.update_self]
    · rw [Function.update_of_ne hi,hlaws,hlaws,he hi]
  unfold factor
  rw [← hrow,Noise.exchange]
  simp only [Function.update_idem,Law.mean_const]

theorem factor_range (K : Site → Word A m → Law A) (P : Sensor A 0 l)
    (j : ↥(box m)) (b a : A) (σ : Ω) : 0 ≤ factor K P j b a σ ∧ factor K P j b a σ ≤ 1 := by
  unfold factor
  exact ⟨(Law.array _).mean_nonneg (fun _ => (Law.positive _ _).le),
    ((Law.array _).mean_mono (fun y => (K 0 (Function.update y j b)).le_one a)).trans_eq
      ((Law.array _).mean_const 1)⟩

theorem factor_bound (K : Site → Word A m → Law A) (P : Sensor A 0 l)
    (j : ↥(box m)) (b a : A) (σ : Ω) : |factor K P j b a σ| ≤ 1 := by
  obtain ⟨h₀,h₁⟩ := factor_range K P j b a σ
  simpa only [abs_of_nonneg h₀] using h₁

theorem factor_mean (K : Site → Word A m → Law A) (P : Sensor A 0 l)
    (j : ↥(box m)) (a : A) (σ : Ω) :
    (∑ b, (P.read σ j.val).mass b * factor K P j b a σ) =
      ((one P m K).output.read σ 0).mass a := by
  let p := Noise.laws P m 0 σ
  let F (y : Word A m) := (K 0 y).mass a
  have hpj : p j = P.read σ j.val := by simp only [p,Noise.laws,child,smul_zero,zero_add]
  have h := Noise.exchange p j (p j) F
  rw [Function.update_eq_self] at h
  change (∑ b, (P.read σ j.val).mass b * (Law.array p).mean (fun y => F (Function.update y j b))) =
    (Law.array p).mean F
  rw [← hpj, h]
  simp only [Law.mean,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection
end
