module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Propagate

/-! A fixed finite set of nonnegative exponents suffices for all
bounded trajectories of a given weight. Coincident exponents are
combined before forming a difference polynomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Insertion.Radial
open scoped Topology RealInnerProductSpace NNReal

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t s p : ℝ}
    {E : Submodule ℝ (Space G Δ)} {x : Space G Δ}

namespace Modes

def powers (b : Modes G Δ p) (a : ℝ) : Finset ℝ :=
  insert 0 (Finset.univ.image (b.power a))

theorem zero_mem (b : Modes G Δ p) (a : ℝ) : 0 ∈ b.powers a := Finset.mem_insert_self _ _

theorem power_mem (b : Modes G Δ p) (a : ℝ) (i : Index G Δ p) :
    b.power a i ∈ b.powers a :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))

theorem nonneg (b : Modes G Δ p) {a d : ℝ} (hd : d ∈ b.powers a) : 0 ≤ d := by
  rcases Finset.mem_insert.mp hd with rfl | h
  · exact le_rfl
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
  exact le_max_left _ _

def term (b : Modes G Δ p) (a r : ℝ) (x : Space G Δ) (d : ℝ) : Space G Δ :=
  (r ^ d)⁻¹ • ∑ i with b.power a i = d, b.component x i

theorem grouped (b : Modes G Δ p) (a : ℝ) {r h : ℝ} (hr : 0 < r)
    (hh : 0 < h) (x : Space G Δ) :
    ∑ d ∈ b.powers a, h ^ d • b.term a r x d =
      ∑ i, (h / r) ^ b.power a i • b.component x i := by
  have hm : ∀ i ∈ Finset.univ, b.power a i ∈ b.powers a := fun i _ => b.power_mem a i
  rw [← Finset.sum_fiberwise_of_maps_to (g := b.power a) hm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [term, smul_smul, ← div_eq_mul_inv, ← Real.div_rpow hh.le hr.le, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ hi => by rw [(Finset.mem_filter.mp hi).2]

theorem expansion (b : Modes G Δ p) (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) (hp : 0 ≤ p) {a r h : ℝ} {u : ℝ → Space G Δ}
    (hu : Propagates G Δ a r u) (hh : 0 < h) (hh' : h ≤ r) :
    ‖u h - ∑ d ∈ b.powers a, h ^ d • b.term a r (u r) d‖ ≤
      (h / r) ^ (p - a) * ‖u r‖ := by
  have ht : UnitRadius (h / r) := ⟨div_pos hh hu.positive, (div_le_one hu.positive).mpr hh'⟩
  rw [b.grouped a hu.positive hh]
  have he := b.approximate hu hc hb hp ht
  rw [div_mul_cancel₀ _ hu.positive.ne'] at he
  exact he

end Modes

/-- The exponent set is common to all vectors, radii and bounded
trajectories with the prescribed homogeneity. -/
theorem finite_powers (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (a L : ℝ) (hp : 0 ≤ a + L) (hf : FiniteDimensional ℝ (Band G Δ (a + L))) :
    ∃ s : Finset ℝ, 0 ∈ s ∧ (∀ d ∈ s, 0 ≤ d) ∧
      ∀ {r : ℝ} {u : ℝ → Space G Δ}, Propagates G Δ a r u →
        ∃ v : ℝ → Space G Δ, ∀ h : ℝ, 0 < h → h ≤ r →
          ‖u h - ∑ d ∈ s, h ^ d • v d‖ ≤ (h / r) ^ L * ‖u r‖ := by
  let b := modes hc hb hf
  refine ⟨b.powers a, b.zero_mem a, fun _ hd => b.nonneg hd, ?_⟩
  intro r u hu
  refine ⟨b.term a r (u r), fun h hh hh' => ?_⟩
  simpa only [add_sub_cancel_left] using b.expansion hc hb hp hu hh hh'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion
end
