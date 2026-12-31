module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Subdivision.Neighbor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A decay exponent above three pays for all fine roots in a
coarse neighborhood. The same bound works for every source
center, with room for three powers of the squared time weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

open Atlas

theorem high_rate {b γ σ : ℝ} (hb : 1 ≤ b) (hγ : 6*σ ≤ γ-3) :
    b ^ (-γ) * b^3 ≤ ((b ^ (-σ))^2)^3 := by
  have h := zero_lt_one.trans_le hb
  rw [← Real.rpow_mul_natCast h.le,← Real.rpow_mul_natCast h.le,
    ← Real.rpow_natCast b 3,← Real.rpow_add h]
  apply Real.rpow_le_rpow_of_exponent_le hb
  push_cast
  linarith

variable {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    [NormedSpace ℝ V] [NormedSpace ℝ W]
    {b n : ℕ} {A τ a L : ℝ}

def around (n b : ℕ) (A : ℝ) (y : Cell n) := patch (n*b) y.center (A/n)

theorem displacement {x : Cell (n*b)} {y : Cell n} (z : Space)
    (ha : 0 < a) (hτ : 0 ≤ τ) (hh : τ * (A/n) ≤ log 2 * a)
    (hx : x ∈ around n b A y) : rate n τ a z y - rate (n*b) τ a z x ≤ log 2 := by
  rw [rate,rate,← sub_div,← mul_sub,div_le_iff₀ ha]
  have he : dist y.center z - dist x.center z ≤ dist x.center y.center := by
    rw [dist_comm x.center y.center]
    exact sub_le_iff_le_add.mpr (dist_triangle _ _ _)
  exact (mul_le_mul_of_nonneg_left (he.trans (mem_filter.mp hx).2) hτ).trans hh

theorem high (A : ℝ) {γ σ : ℝ} (hl : 0 ≤ L) (hγ : 6*σ ≤ γ-3) :
    ∃ C ≥ (1:ℝ), ∀ n b : ℕ, 0 < n → 0 < b →
      ∀ {f : Family (Cell (n*b)) V} {g : Family (Cell n) W}
        (m : Move f g (around n b A) (L*(b:ℝ)^(-γ))) {v : V} {w : W}, m.Transfers v w →
      ‖w‖ ≤ C * (((b:ℝ)^(-σ))^2)^3 * ‖v‖ ∧
      ∀ {τ a : ℝ}, 0 < a → 0 ≤ τ → τ * (A/n) ≤ log 2 * a →
        ∀ (z : Space) {P : V ≃L[ℝ] V} {R : W ≃L[ℝ] W},
        f.Weights P (rate (n*b) τ a z) → g.Weights R (rate n τ a z) →
        ‖R w‖ ≤ C * (((b:ℝ)^(-σ))^2)^3 * ‖P v‖ := by
  obtain ⟨M,hm⟩ := neighbors A
  refine ⟨max 1 (2*L*M),le_max_left ..,?_⟩
  intro n b hn hb f g m v w h
  have hsize (y : Cell n) : ((around n b A y).card:ℝ) ≤ (M:ℝ)*b^3 := by
    exact_mod_cast hm n hn b hb y.center
  have hbase : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have hb' := high_rate hbase hγ
  have he : 2*(L*(b:ℝ)^(-γ))*((M:ℝ)*b^3) ≤
      max 1 (2*L*M)*(((b:ℝ)^(-σ))^2)^3 := by
    refine le_trans ?_ (mul_le_mul (le_max_right ..) hb' (by positivity)
      ((zero_le_one.trans (le_max_left ..))))
    exact le_of_eq (by ring)
  refine ⟨(m.control h (by positivity) (by positivity) hsize).trans
    (mul_le_mul_of_nonneg_right (le_trans ?_ he) (norm_nonneg _)),?_⟩
  · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
      (by norm_num : (1:ℝ) ≤ 2)) (by positivity)
  intro τ a ha hτ hh z P R hp hr
  have hw := m.weighted hp hr (fun _ _ hx => displacement z ha hτ hh hx) h
  exact (m.doubled.control hw (by positivity) (by positivity) hsize).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
