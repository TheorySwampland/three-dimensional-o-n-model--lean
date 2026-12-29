module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Boundary.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell.Local
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Closed rectangles in the time-zero plane have a decreasing basis
of open rectangular neighbourhoods. Each fixed member contains all
lattice observations whose displacement from the patch tends to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Local

open Critical Filter MeasureTheory QFTInfra.Foundation Real Scaling Set
open Footprint (planeLift)
open Separation.Boundary (germ insideAt insideAt_anti)
open Strong.Magnetic (info)
open scoped Topology

/-- The closed coordinate rectangle with the indicated opposite corners. -/
def rectangle (z w : ℂ) : Set ℂ :=
  {x | x.re ∈ Icc z.re w.re ∧ x.im ∈ Icc z.im w.im}

def width (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

def neighborhood (z w : ℂ) (n : ℕ) : Set (Point 2) :=
  insideAt (planeLift z) (planeLift w) (-width n)

variable {z w : ℂ}

theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

theorem width_antitone : Antitone width := by
  intro i j hij
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)

theorem width_tendsto : Tendsto width atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem neighborhood_antitone (z w : ℂ) : Antitone (neighborhood z w) :=
  fun _ _ hij => insideAt_anti _ _ (neg_le_neg (width_antitone hij))

theorem image_rectangle (z w : ℂ) :
    planeLift '' rectangle z w = Icc (planeLift z) (planeLift w) := by
  ext x
  constructor
  · rintro ⟨y,⟨hyr,hyi⟩,rfl⟩
    exact ⟨fun i => by fin_cases i <;> simp [planeLift,hyr.1,hyi.1],
      fun i => by fin_cases i <;> simp [planeLift,hyr.2,hyi.2]⟩
  intro hx
  have hx₀ : x 0 = 0 := le_antisymm (hx.2 0) (hx.1 0)
  refine ⟨Complex.mk (x 1) (x 2),⟨⟨hx.1 1,hx.2 1⟩,⟨hx.1 2,hx.2 2⟩⟩,?_⟩
  funext i
  fin_cases i <;> simp [planeLift,hx₀]

private theorem lift_le (hre : z.re ≤ w.re) (him : z.im ≤ w.im) :
    planeLift z ≤ planeLift w := by
  intro i
  fin_cases i <;> simp [planeLift,hre,him]

theorem neighborhood_rectangular (hre : z.re ≤ w.re) (him : z.im ≤ w.im) (n : ℕ) :
    Block.Unit.Rectangular (neighborhood z w n) := by
  refine ⟨fun i => planeLift z i + -width n,fun i => planeLift w i - -width n,
    fun i => ?_,Or.inl rfl⟩
  linarith only [lift_le hre him i,width_pos n]

private theorem near_interval {a b x d : ℝ} (hab : a ≤ b) (hl : a + -d < x)
    (hr : x < b - -d) (hd : 0 < d) :
    ∃ y, y ∈ Icc a b ∧ dist x y < d := by
  simp only [Real.dist_eq,abs_lt]
  rcases lt_or_ge x a with h|h
  · exact ⟨a,⟨le_rfl,hab⟩,by linarith only [hl],by linarith only [h,hd]⟩
  rcases lt_or_ge b x with k|k
  · exact ⟨b,⟨hab,le_rfl⟩,by linarith only [k,hd],by linarith only [hr]⟩
  exact ⟨x,⟨h,k⟩,by simp [hd]⟩

private theorem thickening_box {u v : Point 2} (huv : u ≤ v) {d : ℝ} (hd : 0 < d) :
    Metric.thickening d (Icc u v) = insideAt u v (-d) := by
  ext x
  rw [Metric.mem_thickening_iff]
  constructor
  · rintro ⟨y,hy,hxy⟩ i
    have h := (dist_le_pi_dist x y i).trans_lt hxy
    rw [Real.dist_eq,abs_lt] at h
    change u i + -d < x i ∧ x i < v i - -d
    exact ⟨by linarith only [hy.1 i,h.1],by linarith only [hy.2 i,h.2]⟩
  intro hx
  choose y hy hy' using fun i => near_interval (huv i) (hx i).1 (hx i).2 hd
  exact ⟨y,⟨fun i => (hy i).1,fun i => (hy i).2⟩,(dist_pi_lt_iff hd).2 hy'⟩

theorem neighborhood_eq (hre : z.re ≤ w.re) (him : z.im ≤ w.im) (n : ℕ) :
    neighborhood z w n = Metric.thickening (width n) (planeLift '' rectangle z w) := by
  rw [image_rectangle z w,thickening_box (lift_le hre him) (width_pos n)]
  rfl

theorem germ_eq (hre : z.re ≤ w.re) (him : z.im ≤ w.im) :
    germ (planeLift '' rectangle z w) = ⨅ n, info (neighborhood z w n) := by
  rw [Separation.Boundary.germ_eq _ width_pos width_tendsto]
  exact iInf_congr fun n => congrArg info (neighborhood_eq hre him n).symm

variable {ι : Type*} {l : Filter ι} {a : ι → Spacing} {A : ι → Set Site} {e : ι → ℝ}

theorem eventually_sites (hre : z.re ≤ w.re) (him : z.im ≤ w.im) (he : Tendsto e l (𝓝 0))
    (hA : ∀ᶠ i in l, ∀ x ∈ A i, ∃ y ∈ rectangle z w, dist (location (a i) x) (planeLift y) ≤ e i)
    (n : ℕ) :
    ∀ᶠ i in l, A i ⊆ location (a i) ⁻¹' neighborhood z w n := by
  filter_upwards [hA,he.eventually_lt_const (width_pos n)] with i hi he'
  intro x hx
  obtain ⟨y,hy,hxy⟩ := hi x hx
  exact (neighborhood_eq hre him n).symm ▸ Metric.mem_thickening_iff.mpr
    ⟨planeLift y,mem_image_of_mem planeLift hy,hxy.trans_lt he'⟩

theorem eventually_information (hre : z.re ≤ w.re) (him : z.im ≤ w.im) (he : Tendsto e l (𝓝 0))
    (hA : ∀ᶠ i in l, ∀ x ∈ A i, ∃ y ∈ rectangle z w, dist (location (a i) x) (planeLift y) ≤ e i)
    (n : ℕ) :
    ∀ᶠ i in l, Cell.information (A i) ≤ Cell.information (location (a i) ⁻¹' neighborhood z w n) := by
  refine (eventually_sites hre him he hA n).mono fun i h => ?_
  rw [Cell.information_eq,Cell.information_eq]
  exact StatisticalMechanics.CenterPlane.observed_mono h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Local
end
