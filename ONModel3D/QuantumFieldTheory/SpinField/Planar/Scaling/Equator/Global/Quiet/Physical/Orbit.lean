module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Orbit.Definition
public import UniqueCFT.Entropy.Loop.Orbit
public import UniqueCFT.Entropy.Contact.Region
import Mathlib.Topology.MetricSpace.Thickening

/-! Circular windows at a fixed physical orbit radius and their cuts
by two moving parallel lines. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Set Metric UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

def thickness (κ : ℝ) : ℝ := 1 / (κ+1)

def arc (u v κ : ℝ) : Set ℂ := ArcLoop.region 1 (thickness κ) u v

private theorem arc_eq_thickening (u v κ : ℝ) :
    arc u v κ = thickening (thickness κ) (ArcLoop.path 1 u v) := by
  rw [arc, ArcLoop.region, thickening_eq_biUnion_ball, swept]

theorem arc_nested (u v : ℝ) : Nested (arc u v) where
  opened _ := by
    rw [arc_eq_thickening]
    exact isOpen_thickening
  window _ := ArcLoop.window _ _ _ _
  inside {s κ} hs _ h := by
    rw [arc_eq_thickening, arc_eq_thickening]
    have hp : 0 < s+1 := add_pos (zero_lt_one.trans hs.1) zero_lt_one
    have ht : thickness κ < thickness s := one_div_lt_one_div_of_lt hp (add_lt_add_left h 1)
    exact (closure_thickening_subset_cthickening _ _).trans
      (cthickening_subset_thickening' (one_div_pos.mpr hp) ht _)

theorem arc_scale {N : ℝ} (hN : 0 < N) (d r u v : ℝ) :
    magnify N (ArcLoop.region d r u v) = ArcLoop.region (N*d) (N*r) u v := by
  have hscale (θ : ℝ) : ArcLoop.orbit (N*d) θ = N • ArcLoop.orbit d θ := by
    rw [ArcLoop.orbit, ArcLoop.orbit, Complex.ofReal_mul, Complex.real_smul, mul_assoc]
  have hmem (z : ℂ) : N • z ∈ ArcLoop.region (N*d) (N*r) u v ↔
      z ∈ ArcLoop.region d r u v := by
    simp only [ArcLoop.mem, hscale, dist_smul₀, Real.norm_eq_abs, abs_of_pos hN,
      mul_lt_mul_iff_right₀ hN]
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (hmem y).mpr hy
  · intro hz
    have hz' : N • (N⁻¹ • z) = z := smul_inv_smul₀ hN.ne' z
    exact ⟨N⁻¹ • z, (hmem _).mp (by rwa [hz']), hz'⟩

variable {A : ℝ → Set ℂ} {e : ℝ}

theorem Nested.pos (h : Nested A) (he : 0 < e) :
    Nested (fun κ => A κ ∩ {z | e*κ < z.re}) where
  opened hκ := (h.opened hκ).inter (isOpen_lt continuous_const Complex.continuous_re)
  window hκ :=
    ⟨((h.opened hκ).inter (isOpen_lt continuous_const Complex.continuous_re)).measurableSet,
      (h.window hκ).bounded.subset inter_subset_left⟩
  inside {_ κ} hs hκ hlt := by
    intro z hz
    have hz' : e*κ ≤ z.re := closure_minimal
      (show {x : ℂ | e*κ < x.re} ⊆ {x | e*κ ≤ x.re} from
        fun x hx => (show e*κ < x.re from hx).le)
      (isClosed_le continuous_const Complex.continuous_re) (closure_mono inter_subset_right hz)
    exact ⟨h.inside hs hκ hlt (closure_mono inter_subset_left hz),
      (mul_lt_mul_of_pos_left hlt he).trans_le hz'⟩

theorem Nested.neg (h : Nested A) (he : 0 < e) :
    Nested (fun κ => A κ ∩ {z | z.re < -(e*κ)}) where
  opened hκ := (h.opened hκ).inter (isOpen_lt Complex.continuous_re continuous_const)
  window hκ :=
    ⟨((h.opened hκ).inter (isOpen_lt Complex.continuous_re continuous_const)).measurableSet,
      (h.window hκ).bounded.subset inter_subset_left⟩
  inside {_ κ} hs hκ hlt := by
    intro z hz
    have hz' : z.re ≤ -(e*κ) := closure_minimal
      (show {x : ℂ | x.re < -(e*κ)} ⊆ {x | x.re ≤ -(e*κ)} from
        fun x hx => (show x.re < -(e*κ) from hx).le)
      (isClosed_le Complex.continuous_re continuous_const) (closure_mono inter_subset_right hz)
    exact ⟨h.inside hs hκ hlt (closure_mono inter_subset_left hz),
      hz'.trans_lt (neg_lt_neg (mul_lt_mul_of_pos_left hlt he))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
end
