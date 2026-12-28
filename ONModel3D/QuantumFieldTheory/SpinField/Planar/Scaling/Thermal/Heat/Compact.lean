module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Pair

/-! Point-kernel convergence on separated compact windows. A joint
limit in the mesh and in each insertion point gives the uniform bound
needed for smearing without any rate assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Kernel

open Critical Collision Filter MeasureTheory QFTInfra.Foundation Set
open Infrared (Dipole)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open scoped Topology

def region (H A : Dipole) : Set Shape :=
  (tsupport H.1 ×ˢ tsupport H.2) ×ˢ (tsupport A.1 ×ˢ tsupport A.2)

def roundPair (b : Spacing) (x : Position) : Position := (rounded b x.1, rounded b x.2)

def round (a r s : Spacing) (u : Shape) : Shape :=
  (roundPair (mesh a r) u.1, roundPair (mesh a s) u.2)

theorem cell_rounded (a : Spacing) (x : Point 2) :
    Collision.cell a (rounded a x) = Collision.cell a x := by
  funext i
  simp [Collision.cell, rounded, latticePoint, mul_div_cancel_left₀ _ a.property.ne']

theorem value_round (ν : State) (z : UnitFn) (a r s : Spacing) (u : Shape) :
    value ν z a r s (round a r s u) = value ν z a r s u := by
  simp only [round, roundPair, value, index, cell_rounded]

theorem round_mem {a r s : Spacing} {H A : Dipole} {u : Shape} (h : density H A a r s u ≠ 0) :
    round a r s u ∈ region H A :=
  ⟨⟨subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_mul h)),
    subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul h))⟩,
    ⟨subset_tsupport _ (left_ne_zero_of_mul (right_ne_zero_of_mul h)),
    subset_tsupport _ (right_ne_zero_of_mul (right_ne_zero_of_mul h))⟩⟩

variable {ν : ℕ → State} {z : UnitFn} {a : ℕ → Spacing} {r s : Spacing}
  {H A : Dipole} {L : Shape → ℝ}

/-- The current-temperature separated point limit on the support of
the four windows. All radii are held fixed during this limit. -/
def PointLimit (ν : ℕ → State) (z : UnitFn) (a : ℕ → Spacing) (r s : Spacing)
    (H A : Dipole) (L : Shape → ℝ) : Prop :=
  ∀ u ∈ region H A, Tendsto (fun p : ℕ × Shape => value (ν p.1) z (a p.1) r s p.2)
    (atTop ×ˢ 𝓝 u) (𝓝 (L u))

private theorem PointLimit.uniform (h : PointLimit ν z a r s H A L)
    (hk : IsCompact (region H A)) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ u ∈ region H A, |value (ν n) z (a n) r s u| ≤ C := by
  refine hk.induction_on (p := fun K => ∃ C ≥ (0 : ℝ),
    ∀ᶠ n in atTop, ∀ u ∈ K, |value (ν n) z (a n) r s u| ≤ C)
    ⟨0, le_rfl, by simp⟩ ?_ ?_ ?_
  · rintro _ _ ht ⟨C, hC, hn⟩
    exact ⟨C, hC, hn.mono fun _ h' _ hu => h' _ (ht hu)⟩
  · rintro _ _ ⟨C, hC, hn⟩ ⟨D, _, hm⟩
    refine ⟨max C D, hC.trans (le_max_left _ _), ?_⟩
    filter_upwards [hn, hm] with n hx hy u hu
    exact hu.elim (fun h' => (hx _ h').trans (le_max_left _ _))
      (fun h' => (hy _ h').trans (le_max_right _ _))
  · intro u hu
    have ht := (h u hu).abs.eventually_le_const (lt_add_one |L u|)
    obtain ⟨V, hV, W, hW, ht'⟩ := mem_prod_iff.mp ht
    refine ⟨W, nhdsWithin_le_nhds hW, |L u| + 1, by positivity, ?_⟩
    exact mem_of_superset hV (fun n hn v hv => ht' (show (n,v) ∈ V ×ˢ W from ⟨hn,hv⟩))

theorem PointLimit.bound (h : PointLimit ν z a r s H A L)
    (hk : IsCompact (region H A)) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ u, density H A (a n) r s u ≠ 0 →
      |value (ν n) z (a n) r s u| ≤ C := by
  obtain ⟨C, hc, hn⟩ := h.uniform hk
  refine ⟨C, hc, ?_⟩
  filter_upwards [hn] with n h' u hu
  rw [← value_round]
  exact h' _ (round_mem hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Kernel
