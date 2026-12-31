module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Widths
public import ONModel3D.StatisticalMechanics.Cylinder.Tail.Upper

/-! At the upper endpoint, the three doubling steps have the same short
width. A single transverse coordinate works for every positive multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High

open Filter Displacement
open Excess (upper)
open Shape (widths width_pos)

variable {N L b d : ℕ+} {β ρ m δ c : ℝ} {k : Fin N}

theorem upper_floor (hρ : 0 < ρ) (hm : 0 < m) (hδ : 0 < δ) (hc : 0 < c) :
    ∀ᶠ L in widths, (L.val:ℝ)^(-2+δ/2) ≤ Shape.field L ρ m (c * upper δ L) := by
  filter_upwards [(Excess.upper_far (show 0 < δ/2 by positivity)).eventually_ge_atTop
    (m/(ρ*c))] with L he
  have hl := width_pos L
  have hu := Excess.upper_pos (δ/2) L
  rw [div_le_iff₀ (by positivity)] at he
  have h : upper δ L = upper (δ/2) L * upper (δ/2) L := by
    rw [upper,upper,← Real.rpow_add hl,add_halves]
  rw [Shape.field,h,Real.rpow_add hl,Real.rpow_neg hl.le,Real.rpow_two]
  change ((L.val:ℝ)^2)⁻¹ * upper (δ/2) L ≤ _
  field_simp
  linarith only [he]

theorem field_of_posterior (hN : 2 ≤ N.val) (hβ : 0 < β) (hk : k ≠ 0)
    (hρ : 0 < ρ) (hm : 0 < m) (hδ : 0 < δ) (hd : δ < 1/32)
    (hc : 0 < c) (hp : Posterior N β (fun L => Shape.field L ρ m (c * upper δ L))) :
    FieldTail k β (fun L => Shape.field L ρ m (c * upper δ L)) := by
  intro ε hε
  have hδ' : 0 < δ/2 := by positivity
  obtain ⟨Q,hQ⟩ := on_widths hN hβ.le hk hδ' (by linarith only [hd])
    (show (0:ℝ) < 1/3 by norm_num) 5
  filter_upwards [hQ,Skew.width_limit.eventually_ge_atTop 4,upper_floor hρ hm hδ hc,
    Cylinder.Tail.upper_small hρ hm hc (by linarith only [hd]) zero_lt_one,
    hp (δ/2/600) (by positivity) Q,Skew.width_limit.eventually_ge_atTop (1/ε)]
    with L hw hx hl hh hs he b d hb hd z hz
  have hsep : 1/3 * lengthScale (δ/2) L.val ≤ (separation z:ℝ) := by
    have ht : L.val ≤ 3 * separation z := hz.trans (Nat.mul_le_mul_left _ (le_max_left _ _))
    have hu : (L.val:ℝ) ≤ 3 * separation z := by exact_mod_cast ht
    linarith only [hu,length_le (by exact_mod_cast L.pos : 1 ≤ (L.val:ℝ)) hδ']
  have hK := hw _ _ _ (double_room hb hd hx hδ') _ hl (hh _ le_rfl) (hs _ _ hb hd) z hsep
  rw [div_le_iff₀ hε] at he
  refine le_of_mul_le_mul_right ?_ (width_pos L)
  rw [mul_right_comm,← pow_succ,mul_comm ε]
  exact hK.trans he

theorem tail_of_posterior (hN : 2 ≤ N.val) (hβ : 0 < β) (hρ : 0 < ρ) (hm : 0 < m)
    (hδ : 0 < δ) (hd : δ < 1/32)
    (hp : ∀ c : ℝ, 0 < c → Posterior N β (fun L => Shape.field L ρ m (c * upper δ L))) :
    Tail N β ρ m δ := by
  let k : Fin N := ⟨1,hN⟩
  have hk : k ≠ 0 := fun he => Nat.one_ne_zero (congrArg Fin.val he)
  exact ⟨k,hk,fun c hc => field_of_posterior hN hβ hk hρ hm hδ hd hc (hp c hc)⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High
end
