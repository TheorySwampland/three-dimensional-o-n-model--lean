module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Iteration

/-! Lift a finite-order heat test from enlarged configurations to
close clusters. A fixed number of enlargement steps consumes arbitrarily
little of the requested exponent and one power of the error reserve. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Filter

theorem Transfer.lift {v v' y w C D E F K : ℝ} {N : ℕ}
    (h : Transfer v y w C E) (hc : 0 ≤ C) (he : 0 ≤ E) (hd : C ≤ D) (hf : E ≤ F)
    (hK : 0 ≤ K) (hD : K*C ≤ D) (hF : K*((N : ℝ)+1)*E ≤ F)
    (hv : |v'| ≤ K * (|v| + (N : ℝ)*E)) :
    Transfer v' y w D F := by
  obtain ⟨L, Q, hq, m, a, U, V, q, hel, hx⟩ := h
  have hD₀ := hc.trans hd
  refine ⟨L, Q, ?_, m, a, U, V, q, ⟨hel.start, ?_, ?_, hel.cost.trans hd,
    hel.cancel.trans hf⟩, ?_⟩
  · exact ⟨hq.positive, hq.cost.trans (mul_le_mul hd
      (add_le_add le_rfl hf) (by positivity) hD₀)⟩
  · intro j
    refine ⟨fun x hxx => ((hel.path j).lower x hxx).trans
      (mul_le_mul_of_nonneg_right hd (sq_nonneg _)), fun x hxx => ?_⟩
    obtain ⟨u, b, hu, hb, ht⟩ := (hel.path j).gradient x hxx
    exact ⟨u, b, hu, hb, ht.trans (mul_le_mul hd (add_le_add le_rfl hf)
      (by positivity) hD₀)⟩
  · exact hel.mass.trans (mul_le_mul_of_nonneg_right hd (abs_nonneg _))
  · calc
      _ ≤ K * (C * |q| + E + (N : ℝ)*E) :=
        hv.trans (mul_le_mul_of_nonneg_left (add_le_add hx le_rfl) hK)
      _ = K*C * |q| + K*((N : ℝ)+1)*E := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hD (abs_nonneg _)) hF

/-- The terminal case can use a different finite witness for each final
configuration. The initial configuration inherits the very same heat
reading and higher magnetic word. -/
theorem Cluster.transfer {α D K δ : ℝ} (hα : 0 < α) (hK : 1 ≤ K) (hδ : 0 < δ) :
    ∀ᶠ S : ℝ in atTop, ∀ {X : Type} {p v : X → ℝ} {ready : X → Prop}
      {Y W : Set ℝ}, Cluster p v ready S α D K (S ^ (-(11 : ℝ))) →
      (∀ z, ready z → ∃ y ∈ Y, ∃ w ∈ W, Transfer (v z) y w
        (S ^ (δ/2)) (S ^ (-(11 : ℝ)))) →
      ∀ x, ∃ y ∈ Y, ∃ w ∈ W, Transfer (v x) y w (S ^ δ) (S ^ (-(10 : ℝ))) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (D / α)
  have hn := (div_lt_iff₀' hα).mp hN
  have hK₀ := zero_lt_one.trans_le hK
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_rpow_atTop (half_pos hδ)).eventually_ge_atTop (K ^ N),
    eventually_ge_atTop (K ^ N * ((N : ℝ)+1))] with S hS hk he X p v ready Y W h ht x
  have hp := zero_lt_one.trans hS
  obtain ⟨z, hz, hv⟩ := h.terminal hS hK (by positivity) hn x
  obtain ⟨y, hy, w, hw, hl⟩ := ht z hz
  refine ⟨y, hy, w, hw, hl.lift (by positivity) (by positivity) ?_ ?_
    (pow_pos hK₀ N).le ?_ ?_ hv⟩
  · exact Real.rpow_le_rpow_of_exponent_le hS.le (half_le_self hδ.le)
  · exact Real.rpow_le_rpow_of_exponent_le hS.le (by norm_num)
  · exact (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ S ^ (δ/2))).trans_eq
      (by rw [← Real.rpow_add hp, add_halves])
  · refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ S ^ (-(11 : ℝ)))).trans_eq ?_
    rw [show -(10 : ℝ) = 1 + -11 by norm_num, Real.rpow_add hp, Real.rpow_one]

/-- It is enough to verify the heat test for separated terminal shapes.
The branch parameters are fixed before the radius tends to infinity. -/
theorem Hierarchy.of_cluster {M : ℝ} {F : ℕ → ℝ → Set ℝ}
    (hc : ∀ i, Bound (F i) M)
    (ht : ∀ i, ∀ δ : ℝ, 0 < δ → ∃ j Y B α D K, Budget Y B ∧ 0 < α ∧ 1 ≤ K ∧
      ∀ᶠ S : ℝ in atTop, ∃ (X : Type) (p v : X → ℝ) (ready : X → Prop),
        F i S ⊆ Set.range v ∧ Cluster p v ready S α D K (S ^ (-(11 : ℝ))) ∧
        ∀ z, ready z → ∃ y ∈ Y S, ∃ w ∈ F j S,
          Transfer (v z) y w (S ^ δ) (S ^ (-(11 : ℝ)))) :
    Hierarchy F M := by
  refine ⟨hc, fun i δ hδ => ?_⟩
  obtain ⟨j, Y, B, α, D, K, hb, hα, hk, hd⟩ := ht i _ (half_pos hδ)
  refine ⟨j, Y, B, hb, ?_⟩
  filter_upwards [hd, Cluster.transfer (D := D) hα hk hδ] with S hs hl x hx
  obtain ⟨X, p, v, ready, hm, h, hterm⟩ := hs
  obtain ⟨z, rfl⟩ := hm hx
  exact hl h hterm z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
