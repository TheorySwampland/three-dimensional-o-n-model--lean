module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Widths
public import ONModel3D.StatisticalMechanics.Cylinder.High.Scale

/-! The uniform high-field estimate for ordered tori. The per-site cutoff
is precisely the cutoff used for the posterior sign estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High

open Filter Displacement

variable {N B : ℕ+} {β h₀ : ℝ}

theorem mesoscopic (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hh₀ : h₀ ≤ 1) (hp : Displacement.Uniform N β B h₀) : Mesoscopic N β B h₀ := by
  intro δ t k hδ hd ht hk P
  obtain ⟨Q,hQ⟩ := on_widths hN hβ.le hk hδ hd ht P
  filter_upwards [hQ,hp (δ/600) (by positivity) Q,Skew.width_limit.eventually_ge_atTop
    ((B.val:ℝ)^3)] with L hw hU hx a b d hs h hh hh'
  have hx' : 1 ≤ (L.val:ℝ) := by exact_mod_cast L.pos
  have hl : (L.val:ℝ)^(-(2:ℝ)) ≤ h := (Real.rpow_le_rpow_of_exponent_le hx'
    (by linarith only [hδ] : -(2:ℝ) ≤ -2+δ)).trans hh
  exact hw _ _ _ (volume_room hs hx hδ) h hh (hh'.trans hh₀) (hU _ _ _ hs h hl hh')

theorem separated (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hh₀ : h₀ ≤ 1) (hp : Displacement.Uniform N β B h₀) : Separated N β B h₀ :=
  Mesoscopic.separated (mesoscopic hN hβ hh₀ hp)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High
end
