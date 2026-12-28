module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.MagneticTrial

/-! A polynomial lattice bound gives domination and the estimate
on the thin diagonal at once. Its exponent can differ from the weight
used in the prepared magnetic packets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial

open Heat Filter MeasureTheory
open Heat.Diagonal (Positions cost gap domain)
open QFTInfra.Foundation (Point)
open scoped Topology

variable {J : Type} [Fintype J] {K : J → Set (Point 2 × Point 2)}
    {α M D s C κ : ℝ} {P : FieldLaw 2} {N : ℕ}
    {G : ℕ → Positions J → ℝ} {g a : Positions J → ℝ} {X Y : Positions J → Layer}

def Coarse (K : J → Set (Point 2 × Point 2)) (α M s C : ℝ)
    (G : ℕ → Positions J → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ᵐ z ∂domain K, |G n z| ≤ C * s ^ M * cost (4*α) z

theorem Coarse.near (h : Coarse K α M s C G)
    (hg : ∀ z, (∀ i, 0 < gap z i) → Tendsto (fun n => G n z) atTop (𝓝 (g z)))
    (D : ℝ) : Diagonal.Near K α M D s C g := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  have he : ∀ᵐ z ∂domain K, ∀ k : ℕ, n ≤ k → |G k z| ≤ C * s ^ M * cost (4*α) z :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun hk => hn k hk
  filter_upwards [he,Diagonal.ae_gap K] with z hz hb _
  exact le_of_tendsto (hg z hb).abs (eventually_atTop.mpr ⟨n,hz⟩)

def Packets (K : J → Set (Point 2 × Point 2)) (P : FieldLaw 2) (κ : ℝ) (N : ℕ)
    (α D s C : ℝ) (a : Positions J → ℝ) (X Y : Positions J → Layer) : Prop :=
  ∀ᵐ z ∂domain K, a z ≠ 0 → (∀ i, s ^ (-D) < gap z i) →
    ∃ A H : ℝ, 0 ≤ H ∧ 4 * |a z| * A * H ≤ C ∧
      (X z).Local (A * cost (2*α) z) ∧ (Y z).Local (A * cost (2*α) z) ∧
      Nonempty ((X z).Prepared P κ s N (H * cost (2*α) z) (s ^ (-(11:ℝ)))) ∧
      Nonempty ((Y z).Prepared P κ s N (H * cost (2*α) z) (s ^ (-(11:ℝ))))

theorem Packets.far (h : Packets K P κ N α D s C a X Y) (hs : 1 ≤ s) (hc : 0 ≤ C)
    {w : ℝ} (hw : ∀ (x : Layer) (B E : ℝ),
      Nonempty (x.Prepared P κ s N B E) → Nonempty (x.Replacement B w E)) :
    Diagonal.Far K α D s w C (fun z => Layer.mixed (a z) (X z) (Y z)) := by
  have hp := zero_lt_one.trans_le hs
  filter_upwards [h] with z hz hg
  by_cases ha : a z = 0
  · rw [Layer.mixed,ha,zero_mul,abs_zero]
    exact mul_nonneg (by positivity) (Diagonal.cost_nonneg _ _)
  obtain ⟨A,H,hH,hC,hx,hy,hX,hY⟩ := hz ha hg
  obtain ⟨r⟩ := hw _ _ _ hX
  obtain ⟨t⟩ := hw _ _ _ hY
  have hh := mul_nonneg hH (Diagonal.cost_nonneg (2*α) z)
  refine (Layer.mixed_bound hx hy (r.response hh (by positivity))
    (t.response hh (by positivity))).trans ?_
  rw [← Diagonal.cost_sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (by positivity)) (sq_nonneg _))
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial
