module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Rim
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Closed
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Torus
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Cycle

/-! The norm of the transfer of a free square section under a constant imaginary
rotation. A periodic section is tiled by free ones, so the logarithm of the
norm grows at most like the pressure increase of the periodic prisms, up to
the boundary bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit

open MeasureTheory Filter LeeYang PhaseDiagram
open FixedCenter.Large (prismGain contact wedge)
open FixedCenter.Large.Charge
open FixedCenter.Large.Cylinder (rotated step square power Plate Bond left right trace_face
  hermitian_rotated integral_cycle square_ofReal rotated_zero vertical lateral edge)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {i j : Fin N} {β t : ℝ} {B E : Type} [Fintype B] [Fintype E] {u v : E → B}


/-- The transfer of a graph with the constant rotation `t`. -/
def strip (hij : i ≠ j) (β t : ℝ) (u v : E → B) : C((B → Spin N) × (B → Spin N), ℂ) :=
  layerKernel β (fun _ => (plane hij).turn) (fun _ => t) (bondPotential N β u v)

/-- Its norm. -/
def stripLevel (hij : i ≠ j) (β t : ℝ) (u v : E → B) : ℝ :=
  level β (fun _ => (plane hij).turn) (fun _ => t) (bondPotential N β u v)

theorem edge_eq_link (hij : i ≠ j) (t : ℝ) (x y : Spin N) :
    edge i j t x y = (plane hij).turn.link (t : ℂ) x.val y.val := by
  rw [plane_link, edge, contact, wedge]
  push_cast
  ring

theorem rotated_eq_strip (hij : i ≠ j) (β t : ℝ) (u v : E → B) :
    rotated i j u v β t = strip (N := N) hij β t u v := by
  ext p
  change Complex.exp (((β / 2 * lateral u v p.1 + β / 2 * lateral u v p.2 : ℝ) : ℂ) +
    β * vertical i j t p.1 p.2) = (Real.exp (bondPotential N β u v p.1 / 2) : ℂ) *
      Complex.exp (β * ∑ x, (plane hij).turn.link (t : ℂ) (p.1 x).val (p.2 x).val) *
        (Real.exp (bondPotential N β u v p.2 / 2) : ℂ)
  rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [vertical, edge_eq_link hij, bondPotential_apply, lateral]
  push_cast
  ring

theorem square_eq_cycle (hβ : 0 ≤ β) (hij : i ≠ j) (t : ℝ) (u v : E → B) (n : ℕ) :
    square (prior B N) (power (prior B N) (rotated i j u v β t) n) =
      cycle (prior B N) (strip hij β t u v) (2 * n) := by
  have h1 := integral_cycle (ρ := prior B N) (hermitian_rotated (N := N) (i := i) (j := j)
    (u := u) (v := v) (β := β) t) n
  have h2 := integral_ring (μ := prior B N)
    (layerKernel_hermitian (V := bondPotential N β u v) hβ (fun _ => (plane hij).turn) fun _ => t)
    (layerKernel_positive hβ _ _) (2 * n)
  rw [rotated_eq_strip hij] at h1 ⊢
  exact Complex.ofReal_injective (h1.symm.trans h2)

theorem square_step (hβ : 0 ≤ β) (hij : i ≠ j) (u v : E → B) (n : ℕ) :
    square (prior B N) (power (prior B N) (step (N := N) u v β) n) =
      cycle (prior B N) (strip hij β 0 u v) (2 * n) := by
  rw [← square_eq_cycle hβ hij, square_ofReal (rotated_zero i j u v β)]

/-- The norm of the free section grows at most like the pressure of the prisms. -/
theorem log_stripLevel_le (hij : i ≠ j) (hβ : 0 ≤ β) (ht : t ≠ 0) (k : Fin 3) (L : ℕ) {M : ℕ}
    [NeZero M] (hM : 2 * L + 1 ∣ M) {g : ℝ}
    (hg : ∀ᶠ n : ℕ in atTop, prismGain β i j (n + 1) M t ≤ g) :
    Real.log (stripLevel (N := N) hij β t (left (k := k) (L := L)) right) ≤
      Real.log (stripLevel (N := N) hij β 0 (left (k := k) (L := L)) right) +
        ((2 * L + 1) ^ 2 * (t ^ 2 / 2 * g) + β * (2 * (2 * L + 1))) := by
  let e : ℝ := (2 * L + 1) ^ 2 * (t ^ 2 / 2 * g) + β * (2 * (2 * L + 1))
  let c (s : ℝ) (n : ℕ) := cycle (prior (Plate k L) N) (strip hij β s (left (k := k) (L := L)) right) n
  have hp (s : ℝ) (n : ℕ) : 0 < c s n := cycle_pos hβ _ _ _ n
  have h2 : Tendsto (fun J : ℕ => 2 * J) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num)
  have hl (s : ℝ) := (tendsto_log_cycle hβ (fun _ : Plate k L => (plane hij).turn) (fun _ => s)
    (bondPotential N β (left (k := k) (L := L)) right)).comp h2
  have hlim := (hl 0).add_const e
  refine le_of_tendsto_of_tendsto (hl t) hlim ?_
  obtain ⟨n₀, hn⟩ := eventually_atTop.mp hg
  filter_upwards [eventually_ge_atTop n₀] with J hJ
  have h := trace_face (N := N) (k := k) hij hβ ht hM J (hn (2 * J + 1) (by omega))
  rw [square_eq_cycle hβ hij, square_step hβ hij] at h
  have h3 := Real.log_le_log (hp t (2 * J)) h
  rw [Real.log_mul (Real.exp_pos _).ne' (hp 0 (2 * J)).ne', Real.log_exp] at h3
  have h4 : (0:ℝ) < ((2 * J : ℕ) : ℝ) + 2 := by positivity
  change Real.log (c t (2 * J)) / (((2 * J : ℕ) : ℝ) + 2) ≤
    Real.log (c 0 (2 * J)) / (((2 * J : ℕ) : ℝ) + 2) + e
  rw [div_add' _ _ _ h4.ne', div_le_div_iff_of_pos_right h4]
  refine h3.trans (le_of_eq ?_)
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit
end
