module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Forecast.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Layers.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The actual lower strip fits inside the finite box and lies on
the negative side of the same discretized separation scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast

open Filter Finset StatisticalMechanics Critical
open QFTInfra.Foundation (Point radius)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery (location)
open Selection.Letter.Packet.Field.Plane.Vertex (stripBelow)
open scoped Topology Classical

def windowSize (b R : ℝ) : ℕ := 1000 + ⌈800*R/b⌉₊

theorem windowSize_large (b R : ℝ) : 1000 ≤ windowSize b R :=
  Nat.le_add_right _ _

private theorem coordinate_le_radius (z : Point 2) (i : Fin 3) : |z i| ≤ radius z := by
  have ht : (z i)^2 ≤ radius z^2 := by
    rw [Stress.Geometry.radius_sq,dotProduct]
    simp only [pow_two]
    exact single_le_sum (fun j _ => mul_self_nonneg (z j)) (mem_univ i)
  exact (sq_le_sq.mp ht).trans_eq (abs_of_nonneg (Real.sqrt_nonneg _))

theorem strip_site_bounds {a : Spacing} {b R : ℝ} (hb : 0 < b)
    (hLarge : 2 ≤ b/(400*a.val)) {x : Site} (hx : location a x ∈ stripBelow b R) :
    x ∈ box (windowSize b R * screenRadius b a) ∧ x 0 ≤ -400*(screenRadius b a:ℤ) := by
  have ha : 0 < a.val := a.property
  have hs := screen_lower hLarge
  have hB : 800*R/b ≤ (windowSize b R:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
  have hBox : R/a.val ≤ (windowSize b R:ℝ)*screenRadius b a := by
    have h := mul_le_mul hB hs (by positivity : 0 ≤ b/(800*a.val))
      (Nat.cast_nonneg (windowSize b R))
    have he : (800*R/b)*(b/(800*a.val)) = R/a.val := by field_simp [hb.ne',ha.ne']
    rwa [he] at h
  have hx₀ : a.val * (x 0:ℝ) ≤ -b := hx.1
  have hx' : (x 0:ℝ) ≤ -(b/a.val) := by
    rw [← neg_div,le_div_iff₀ ha,mul_comm]
    exact hx₀
  have hS : (400:ℝ)*screenRadius b a ≤ b/a.val := by
    have hf : (screenRadius b a:ℝ) ≤ b/(400*a.val) :=
      Nat.floor_le (by positivity)
    have he : (400:ℝ)*(b/(400*a.val)) = b/a.val := by field_simp [ha.ne']
    exact (mul_le_mul_of_nonneg_left hf (by norm_num)).trans_eq he
  refine ⟨?_,by exact_mod_cast (hx'.trans (neg_le_neg hS))⟩
  rw [PhaseDiagram.Pressure.box_mem_iff]
  intro i
  have hloc := (coordinate_le_radius (location a x) i).trans hx.2
  change |a.val*(x i:ℝ)| ≤ R at hloc
  rw [abs_mul,abs_of_pos ha,mul_comm,← le_div_iff₀ ha] at hloc
  have hi : |(x i:ℝ)| ≤ ((windowSize b R * screenRadius b a:ℕ):ℝ) := by
    push_cast
    exact hloc.trans hBox
  exact abs_le.mp (by exact_mod_cast hi)

def belowSites (a : Spacing) (b R : ℝ) : Finset Site :=
  (box (windowSize b R * screenRadius b a)).filter fun x => location a x ∈ stripBelow b R

theorem belowSites_subset (a : Spacing) (b R : ℝ) :
    belowSites a b R ⊆ box (windowSize b R * screenRadius b a) := filter_subset _ _

theorem belowSites_height {a : Spacing} {b R : ℝ} (hb : 0 < b)
    (hLarge : 2 ≤ b/(400*a.val)) :
    ∀ x ∈ belowSites a b R, x 0 ≤ -400*(screenRadius b a:ℤ) :=
  fun _ hx => (strip_site_bounds hb hLarge (mem_filter.mp hx).2).2

theorem belowSites_full {a : Spacing} {b R : ℝ} (hb : 0 < b)
    (hLarge : 2 ≤ b/(400*a.val)) :
    location a ⁻¹' stripBelow b R ⊆ (belowSites a b R : Set Site) := by
  intro x hx
  exact mem_filter.mpr ⟨(strip_site_bounds hb hLarge hx).1,hx⟩

theorem layer_windowSize {d : ℝ} (hd : 0 < d) (n : ℕ) :
    (windowSize (d/(4*(1+(n:ℝ)))^2) d⁻¹:ℝ) + 1 ≤
      (1002+12800/d^2)*((n:ℝ)+1)^2 := by
  let b := d/(4*(1+(n:ℝ)))^2
  have hu := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 800*d⁻¹/b)).le
  have he : 800*d⁻¹/b = (12800/d^2)*((n:ℝ)+1)^2 := by
    unfold b
    field_simp [hd.ne']
    ring
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hs : 1 ≤ ((n:ℝ)+1)^2 := one_le_pow₀ (by linarith)
  unfold windowSize
  push_cast
  change 1000 + (⌈800*d⁻¹/b⌉₊:ℝ) + 1 ≤ _
  rw [he,add_mul]
  rw [he] at hu
  linarith only [hu,mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ 1002 by norm_num)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast
end
