module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Absorb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Upper

/-! The same two-point majorant on depleted ordinary graphs and on
graphs with an exterior block identified. Only the latter graph
needs a peak and a separation hypothesis. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Bridge
open Ring.Patch (oneRoot)

variable {β : ℝ} {N r : ℕ} {z : Site}

theorem free (hb : β ∈ Set.Ioc 0 betaChi) {P : Site → ↥(box N)}
    (hp : ∀ u ∈ box (3*r), (P u).val = z + u) {q : ↥(box N) → ℝ} (hq : q ≤ 1)
    (u : Site) (hu : u ∈ box (3*r)) (v : Site) (hv : v ∈ box (3*r)) :
    response (freeGraph hb.1.le (box N)) q (P u) (P v) ≤
      2 * spinTwoPoint (XY.freeState β) (v-u) := by
  refine (Arrival.response_le hb.1.le hq (P u) (P v)).trans ?_
  rw [hp u hu,hp v hv,add_sub_add_left_eq_sub,two_mul]
  exact le_add_of_nonneg_right ((free_regular hb).nonneg _)

def Cover (H : ℕ) : Prop :=
  ∀ β, ∀ hb : β ∈ Set.Icc (betaChi/2) betaChi, ∀ i : ℕ, Weak.Peak β i →
    ∀ N : ℕ, ∀ S : Finset ↥(box N), ∀ z : Site, ∀ P : Site → ↥(box N),
      (∀ u ∈ box (3*2^i), (P u).val = z + u) →
      (∀ u ∈ box (3*2^i), ∀ x ∈ S, (↑(H*2^i:ℕ):ℝ) ≤ 4 * ‖x.val - (P u).val‖) →
      ∀ q : Option ↥(box N) → ℝ, q ≤ 1 →
      ∀ u ∈ box (3*2^i), ∀ v ∈ box (3*2^i),
        response (Ring.identify (freeGraph (in_band hb).1.le (box N)) (oneRoot S)) q
          (some (P u)) (some (P v)) ≤ 2 * spinTwoPoint (XY.freeState β) (v-u)

theorem cover (ht : Current.BoundedTwist) : ∃ H : ℕ, 1 ≤ H ∧ Cover H := by
  obtain ⟨C,hC,hu⟩ := Weak.remote_upper ht
  obtain ⟨H,hH,he⟩ := absorb (zero_le_one.trans hC)
  refine ⟨H,hH,?_⟩
  intro β hb i h N S z P hp hs q hq u h₁ v h₂
  have hh : 1 ≤ H*2^i := one_le_mul_of_one_le_of_one_le hH (one_le_pow₀ one_le_two)
  refine (hu β (in_band hb) _ hh N S q hq _ _ (hs u h₁) (hs v h₂)).trans ?_
  rw [hp u h₁,hp v h₂,add_sub_add_left_eq_sub,two_mul]
  exact add_le_add le_rfl (he β hb i h u h₁ v h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
