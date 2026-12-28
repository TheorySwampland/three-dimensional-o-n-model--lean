module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Record

/-! Whole-lattice vanishing for a zero magnetic insertion in Ir8 (9).
At each radius compare its conditional mean with the sign on the wall
sixty-four times farther out. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Filter
open scoped Topology

/-- The scaled conditional prediction, before taking its absolute
moment. At each lattice row the multiplier is common to both walls. -/
def layer (L : ℕ → Row) (G : ℝ → ℝ) (H : Dipole) (r S z : ℕ → ℝ) (j : ℕ) (a : ℝ)
    (i : ℕ) : Observable :=
  z i • (L i).prediction G H (r i) (a * (((2:ℝ)^j)⁻¹ * S i))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The high-event comparison and bounded magnetic reconstruction
at each fixed exterior radius. -/
def Exterior (L : ℕ → Row) (G : ℝ → ℝ) (H : Dipole) (r S z : ℕ → ℝ) (Δ : ℝ) (x : V) : Prop :=
  ∀ j : ℕ, HighEvent (Row.state ∘ L) (layer L G H r S z j 1)
      (fun k => back L G H r S z (j+k)) Δ ∧
    ∀ (t : ℝ) (ht : 0 < t), Record (Row.state ∘ L) (layer L G H r S z j 1)
      (fun i => score (layer L G H r S z j 64 i) ht) x

variable {L : ℕ → Row} {G : ℝ → ℝ} {H : Dipole} {r S z : ℕ → ℝ} {Δ p : ℝ} {x : V}

/-- The larger-wall signs are tested after a fixed inner cutoff has
been chosen. The soft sign parameter may be arbitrarily small. -/
theorem Exterior.vanish (h : Exterior L G H r S z Δ x) (hx : x = 0)
    (hS : Tendsto S atTop atTop) (hz : ∀ i, 0 < z i) (hgap : p < 4*Δ)
    (hb : ∀ (j : ℕ) (b : ℝ), ((2:ℝ)^j)^p < b → ∀ᶠ i in atTop, back L G H r S z j i < b)
    (j : ℕ) : Tendsto (full L G H r S z j) atTop (𝓝 0) := by
  have hn (i : ℕ) : 0 ≤ full L G H r S z j i :=
    mul_nonneg (hz i).le (fullPrediction_nonneg ..)
  refine tendsto_order.mpr ⟨fun _ ha => Eventually.of_forall fun i => ha.trans_le (hn i),
    fun b h₀ => ?_⟩
  obtain ⟨he, hr⟩ := h j
  have hδ := half_pos h₀
  have ht := (hr _ hδ).vanish hx (fun _ => score_bound _ hδ)
    (fun _ hε => he.truncate hgap (fun k => hb (j+k)) hε)
  filter_upwards [hS.eventually_gt_atTop 0, ht.eventually_lt_const hδ] with i hi hu
  have hs : 1 * (((2:ℝ)^j)⁻¹ * S i) ≤ 64 * (((2:ℝ)^j)⁻¹ * S i) :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  exact ((L i).full_le_pairing G H (r i) hs (hz i).le hδ).trans_lt
    ((add_lt_add_of_lt_of_le hu le_rfl).trans_eq (add_halves b))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
