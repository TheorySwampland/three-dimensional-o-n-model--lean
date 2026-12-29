module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Arc.Orbit

/-! # Order exchange between two moving states -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Arc

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {U : ℂ → H →L[ℂ] H} {ξ Ω : H} {X Y : H →L[ℂ] H} {C D A B : ℝ}

theorem orbit_mixed {x M N P : ℝ}
    (ht : ∀ v, inner ℂ ξ (U x v) = inner ℂ (U (-(x : ℂ)) ξ) v)
    (hξ : ‖U (-(x : ℂ)) ξ - ξ‖ ≤ M * |x|)
    (hΩ : ‖U (-(x : ℂ)) Ω - Ω‖ ≤ P * |x|)
    (hb : ‖ξ‖ ≤ D) (ho : ‖Ω‖ ≤ C) (hx : ‖X‖ ≤ A) (hy : ‖Y‖ ≤ B)
    (hu : ‖U x‖ ≤ 1) (hv : ‖U (-(x : ℂ))‖ ≤ 1)
    (hc : ‖inner ℂ ξ ((Y * (U x * X * U (-(x : ℂ))) -
      (U x * X * U (-(x : ℂ))) * Y) Ω)‖ ≤ N * |x|) :
    ‖orbit U ξ Ω X Y x - orbit U ξ Ω Y X (-(x : ℂ))‖ ≤
      (N + M * (A * (B * C)) + D * (B * (A * P))) * |x| := by
  let v := X (U (-(x : ℂ)) (Y Ω))
  have he : orbit U ξ Ω X Y x - orbit U ξ Ω Y X (-(x : ℂ)) =
      inner ℂ ξ ((Y * (U x * X * U (-(x : ℂ))) -
        (U x * X * U (-(x : ℂ))) * Y) Ω) +
      orbit U (U (-(x : ℂ)) ξ - ξ) Ω Y X (-(x : ℂ)) +
      orbit U ξ (Ω - U (-(x : ℂ)) Ω) X Y x := by
    change inner ℂ ξ (Y (U x (X Ω))) - inner ℂ ξ v =
      inner ℂ ξ (Y (U x (X (U (-(x : ℂ)) Ω))) - U x v) + _ + _
    simp only [orbit, map_sub, inner_sub_left, inner_sub_right, ht v]
    dsimp only [v]
    abel
  have hleft : ‖orbit U (U (-(x : ℂ)) ξ - ξ) Ω Y X (-(x : ℂ))‖ ≤
      (M * |x|) * (A * (B * C)) :=
    orbit_bound hξ ho hy hx hv
  have hright : ‖orbit U ξ (Ω - U (-(x : ℂ)) Ω) X Y x‖ ≤
      D * (B * (A * (P * |x|))) :=
    orbit_bound hb (by rwa [norm_sub_rev]) hx hy hu
  rw [he]
  refine (norm_add_le ..).trans ((add_le_add (norm_add_le ..) le_rfl).trans ?_)
  calc
    _ ≤ N * |x| + (M * |x|) * (A * (B * C)) + D * (B * (A * (P * |x|))) :=
      add_le_add (add_le_add hc hleft) hright
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Arc
end
