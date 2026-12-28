module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Merge

/-! From estimates in one copy to the quadratic cost in both copies.
The two applications of the magnetic estimate are made before the
integration, at a common tuple of leg positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram XY

namespace Layer

/-- The two placements of the heat mark with a signed weight. -/
def mixed (a : ℝ) (x y : Layer) : ℝ := a * (placement x y + placement y x)

/-- One local layer with its own magnetic normalization `u`. -/
def lattice {I : Type} (w : Charge I → ℝ) (p r : Charge I) (b τ u : ℝ)
    (x : Charge I) : Layer :=
  ⟨u * w x, u * (Angle.pair w p x / w p), u * τ * Angle.thermal w r b x,
    u * τ * (Angle.triple w p r x / w p - b * (Angle.pair w p x / w p))⟩

theorem lattice_placement {I : Type} (w : Charge I → ℝ) (p r : Charge I) (b τ u v : ℝ)
    (x y : Charge I) :
    placement (lattice w p r b τ u x) (lattice w p r b τ v y) =
      u * v * τ * Angle.placement w p r b x y := by
  simp only [placement, lattice, Angle.placement, Angle.joint, Angle.response, Angle.thermal]
  ring

theorem lattice_mixed {I : Type} (w : Charge I → ℝ) (p r : Charge I) (b τ u v a : ℝ)
    (x y : Charge I) :
    mixed a (lattice w p r b τ u (x/y)) (lattice w p r b τ v (x*y)) =
      a * u * v * τ * (Angle.merged w p r x y / w p) := by
  rw [mixed, lattice_placement, lattice_placement, ← Angle.off_diagonal w p r b]
  ring

variable {x y : Layer} {a P Q : ℝ}

theorem mixed_bound (hx : x.Local P) (hy : y.Local P) (hX : x.Response Q)
    (hY : y.Response Q) : |mixed a x y| ≤ 4 * |a| * P * Q := by
  rw [mixed, abs_mul]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (bound hx hY) (bound hy hX))) (abs_nonneg a)).trans_eq (by ring)

end Layer

namespace Diagonal

variable {J : Type} [Fintype J]
  {K : J → Set (Point 2 × Point 2)} {z : Positions J} {Δ D S w C M : ℝ}

/-- Two copies of the same pair singularity in unit window coordinates. -/
theorem cost_sq (Δ : ℝ) (z : Positions J) :
    cost (2*Δ) z ^ 2 = cost (4*Δ) z := by
  unfold cost
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Real.rpow_mul_natCast (gap_nonneg z i)]
  push_cast
  ring_nf

theorem cost_nonneg (p : ℝ) (z : Positions J) : 0 ≤ cost p z :=
  Finset.prod_nonneg fun i _ => Real.rpow_nonneg (gap_nonneg z i) _

private theorem layer_bound {x y : Layer} {a R P Q : ℝ}
    (hx : x.Local (P * cost (2*Δ) z)) (hy : y.Local (P * cost (2*Δ) z))
    (hX : x.Response (Q * cost (2*Δ) z * R)) (hY : y.Response (Q * cost (2*Δ) z * R))
    (hR : 0 ≤ R) (ha : 4 * |a| * P * Q ≤ C) :
    |Layer.mixed a x y| ≤ C * R * cost (4*Δ) z := by
  refine (Layer.mixed_bound hx hy hX hY).trans ?_
  rw [← cost_sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha hR) (sq_nonneg _))
  exact le_of_eq (by ring)

variable {a : Positions J → ℝ} {x y : Positions J → Layer}

/-- Away from the thin diagonal it suffices to control responses of
magnetic tables, including the two legs of each replacing packet. -/
theorem far_of_packet (hS : 1 ≤ S)
    (h : ∀ᵐ z ∂domain K, (∀ i, S ^ (-D) < gap z i) →
      ∃ P Q : ℝ, 0 ≤ Q ∧ 4 * |a z| * P * Q ≤ C ∧
      (x z).Local (P * cost (2*Δ) z) ∧ (y z).Local (P * cost (2*Δ) z) ∧
      Nonempty ((x z).Replacement (Q * cost (2*Δ) z) w (S ^ (-(11 : ℝ)))) ∧
      Nonempty ((y z).Replacement (Q * cost (2*Δ) z) w (S ^ (-(11 : ℝ))))) :
    Far K Δ D S w C (fun z => Layer.mixed (a z) (x z) (y z)) := by
  have hp := zero_lt_one.trans_le hS
  filter_upwards [h] with z hz hg
  obtain ⟨P, Q, hQ, ha, hx, hy, ⟨X⟩, ⟨Y⟩⟩ := hz hg
  have hq := mul_nonneg hQ (cost_nonneg (2*Δ) z)
  exact layer_bound hx hy (X.response hq (by positivity))
    (Y.response hq (by positivity)) (by positivity) ha

theorem near_of_layer (hS : 1 ≤ S)
    (h : ∀ᵐ z ∂domain K, (∃ i, gap z i ≤ S ^ (-D)) →
      ∃ P Q : ℝ, 4 * |a z| * P * Q ≤ C ∧
      (x z).Local (P * cost (2*Δ) z) ∧ (y z).Local (P * cost (2*Δ) z) ∧
      (x z).Response (Q * cost (2*Δ) z * S ^ M) ∧
      (y z).Response (Q * cost (2*Δ) z * S ^ M)) :
    Near K Δ M D S C (fun z => Layer.mixed (a z) (x z) (y z)) := by
  have hp := zero_lt_one.trans_le hS
  filter_upwards [h] with z hz hg
  obtain ⟨P, Q, ha, hx, hy, hX, hY⟩ := hz hg
  exact layer_bound hx hy hX hY (by positivity) ha

end Diagonal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
