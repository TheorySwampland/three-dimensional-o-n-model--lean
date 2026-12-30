module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Readout
import Mathlib.Tactic.Ring

/-! On one fixed symmetric interval the line stays inside the
positive equivariant probability tables, uniformly in the field law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval

open Reference MeasureTheory Critical
open Selection.Letter.Packet.Field
open Recovery.Letter.Restart.Symmetry (Group3)
open UniqueCFT.Report (Law)

variable {A : Type} [Fintype A] {φ : Group3 →* Equiv.Perm A}
    {P T : Reader A} {p : Law A} {s₀ s κ δ : ℝ}

theorem Affine.finite (h : Affine T p s₀ s P) (ht : FiniteReadout φ T)
    (hp : ∀ g b, p.mass ((φ g).symm b) = p.mass b) : FiniteReadout φ P := by
  constructor
  · intro b
    obtain ⟨X,hX,hx⟩ := ht.1 b
    let Y : Recovery.Layer.Match.Sphere.Row := { X with
      rule := fun z => p.mass b + s/s₀ * (X.rule z - p.mass b)
      continuous := continuous_const.add (continuous_const.mul (X.continuous.sub continuous_const)) }
    refine ⟨Y,hX,fun ω => ?_⟩
    rw [h,rowMass,hx]
    rfl
  intro g ω b
  rw [h,h,rowMass,rowMass,hp,ht.2]

theorem Affine.near (h : Affine T p s₀ s P) (hs₀ : 0 < s₀) (hδ : 0 < δ)
    (hs : |s-s₀| ≤ radius s₀ κ δ) (μ : FieldLaw 2) : Near μ T δ P := by
  have hc : Affine T p s₀ s₀ T := fun ω b => (rowMass_center hs₀ T p ω b).symm
  have hb : |s-s₀| / s₀ ≤ δ/4 := (div_le_iff₀ hs₀).mpr
    (hs.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine (integral_mono (discrepancy_integrable μ P T) (integrable_const _)
    (h.variation hc hs₀)).trans_lt ?_
  rw [integral_const,probReal_univ,one_smul]
  exact (mul_le_mul_of_nonneg_right hb zero_le_two).trans_lt
    ((show δ/4*2 = δ/2 by ring).trans_lt (half_lt_self hδ))

theorem Affine.read (h : Affine T p s₀ s P) (hs₀ : 0 < s₀)
    (ℓ : (Field 2 → A → ℝ) →ₗ[ℝ] ℝ)
    (hp : ℓ (fun _ => p.mass) = 0) (ht : ℓ (masses T) = s₀) :
    ℓ (masses P) = s := by
  have he : masses P = (fun _ => p.mass) + (s/s₀) • (masses T - fun _ => p.mass) :=
    funext fun ω => funext (h ω)
  rw [he,map_add,map_smul,map_sub,ht,hp,zero_add,sub_zero,smul_eq_mul,div_mul_cancel₀ _ hs₀.ne']

structure Segment (φ : Group3 →* Equiv.Perm A) (T : Reader A) (p : Law A)
    (s₀ κ δ r : ℝ) (U : ℝ → Reader A) : Prop where
  positive : 0 < r
  small : r ≤ s₀/2
  center : U s₀ = T
  affine : ∀ s, |s-s₀| ≤ r → Affine T p s₀ s (U s)
  floor : ∀ s, |s-s₀| ≤ r → ∀ ω b, κ/2 ≤ ((U s).law ω).mass b
  finite : ∀ s, |s-s₀| ≤ r → FiniteReadout φ (U s)
  near : ∀ s, |s-s₀| ≤ r → ∀ μ, Near μ T δ (U s)
  bound : ∀ s t, |s-s₀| ≤ r → |t-s₀| ≤ r → ∀ μ, distance μ (U s) (U t) ≤ 2/s₀ * |s-t|

theorem segment (ht : FiniteReadout φ T) (hp : ∀ g b, p.mass ((φ g).symm b) = p.mass b)
    (hs₀ : 0 < s₀) (hκ : 0 < κ) (hδ : 0 < δ) (hb : ∀ ω b, κ ≤ (T.law ω).mass b) :
    ∃ U, Segment φ T p s₀ κ δ (radius s₀ κ δ) U := by
  have hr := radius_pos hs₀ hκ hδ
  have he (s : ℝ) : ∃ P, |s-s₀| ≤ radius s₀ κ δ → Affine T p s₀ s P := by
    by_cases hs : |s-s₀| ≤ radius s₀ κ δ
    · obtain ⟨P,hP⟩ := affine hs₀ hκ hb p hs
      exact ⟨P,fun _ => hP⟩
    exact ⟨T,fun h => False.elim (hs h)⟩
  choose U hU using he
  refine ⟨U,hr,min_le_left _ _,(hU s₀ (by simpa using hr.le)).center hs₀,hU,?_,
    fun s hs => (hU s hs).finite ht hp,fun s hs => (hU s hs).near hs₀ hδ hs,
    fun s t hs ht' => (hU s hs).bound (hU t ht') hs₀⟩
  intro s hs ω b
  rw [hU s hs]
  exact rowMass_floor hs₀ hb p hs ω b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval
end
