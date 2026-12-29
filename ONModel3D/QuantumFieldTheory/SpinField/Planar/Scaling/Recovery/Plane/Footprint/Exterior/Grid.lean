module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Grid.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Grid.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Slit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The finite grid geometry gives the small prediction gap for the
actual planar angle records of the critical free law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior.Grid

open Critical Filter Finset MeasureTheory Set StatisticalMechanics
open NonGaussian (betaChi)
open Stress.Fixed.Gap.Report (Test)
open Scaling.Equator.Arm.Opening.Guard (Flat)
open Scaling.Equator.Prior.Square (coordinate_norm)
open Hole.Rectangle (coord)
open scoped Topology

variable {D : Set ℂ}

def lineRecord (a : Spacing) (g : Cover D) (w d : ℝ) (hD : Bornology.IsBounded D)
    (i : Line g) : Finset Site := by
  classical
  exact (missing a g w hD).filter fun x => position a x ∈ line g w d i

def cornerRecord (a : Spacing) (g : Cover D) (w d : ℝ) (hD : Bornology.IsBounded D)
    (i : Corner g) : Finset Site := by
  classical
  exact (missing a g w hD).filter fun x => position a x ∈ corner g w d i

variable {a : Spacing} {g : Cover D} {w d : ℝ} {hD : Bornology.IsBounded D} {x y : Site}

theorem mem_lineRecord {i : Line g} : x ∈ lineRecord a g w d hD i ↔
    x ∈ missing a g w hD ∧ position a x ∈ line g w d i := by
  classical
  exact Finset.mem_filter

theorem mem_cornerRecord {i : Corner g} : x ∈ cornerRecord a g w d hD i ↔
    x ∈ missing a g w hD ∧ position a x ∈ corner g w d i := by
  classical
  exact Finset.mem_filter

theorem flat_retained (a : Spacing) (g : Cover D) (w : ℝ) : Flat (retained a g w) :=
  fun _ hx => (mem_sites.mp (mem_retained.mp hx)).1

theorem flat_missing (a : Spacing) (g : Cover D) (w : ℝ) (hD : Bornology.IsBounded D) :
    Flat (missing a g w hD) :=
  fun _ hx => (mem_sites.mp (mem_missing.mp hx).1).1

theorem record_split (a : Spacing) (g : Cover D) {w d : ℝ} (hD : Bornology.IsBounded D)
    (hw : w ≤ 2*d) : missing a g w hD =
      univ.biUnion (lineRecord a g w d hD) ∪ univ.biUnion (cornerRecord a g w d hD) := by
  ext x
  simp only [Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and,mem_lineRecord,mem_cornerRecord]
  constructor
  · intro hx
    obtain ⟨h,inot⟩ := mem_missing.mp hx
    obtain ⟨h₀,hxD⟩ := mem_sites.mp h
    have hz : position a x ∈ D \ patch g w :=
      ⟨hxD,fun h => inot (mem_sites.mpr ⟨h₀,h⟩)⟩
    rcases missing_piece g hw hz with ⟨i,hi⟩ | ⟨i,hi⟩
    · exact Or.inl ⟨i,hx,hi⟩
    · exact Or.inr ⟨i,hx,hi⟩
  · rintro (⟨_,hx,_⟩ | ⟨_,hx,_⟩) <;> exact hx

private theorem site_distance (k : Fin 3) : |location a x k-location a y k| ≤ a.val*‖x-y‖ := by
  have h := coordinate_norm (x-y) k
  rw [Pi.sub_apply,Int.cast_sub] at h
  change |a.val*(x k:ℝ)-a.val*(y k:ℝ)| ≤ _
  rw [← mul_sub,abs_mul,abs_of_pos a.property]
  exact mul_le_mul_of_nonneg_left h a.property.le

theorem line_geometry {b M : ℝ} (hM : ∀ z ∈ D, ‖z‖ ≤ M)
    (hw : 0 ≤ w) (hwd : w ≤ d) (hwb : w ≤ b) (hd : 4*d < g.side) (i : Line g) :
    ∃ (q : Fin 2) (c : ℝ),
      (∀ x ∈ lineRecord a g w d hD i, |location a x q.succ-c| ≤ b ∧
        ∀ k : Fin 2, |location a x k.succ| ≤ M) ∧
      (∀ x : Site, x 0 = 0 → ∀ y ∈ lineRecord a g w d hD i, a.val*‖x-y‖ ≤ d →
        x ∈ retained a g w ∨ |location a x q.succ-c| ≤ b) := by
  refine ⟨i.2.1,edge g.side i.1.val i.2.1 i.2.2, ?_, ?_⟩
  · intro x hx
    have he := (mem_lineRecord.mp hx).2
    have hn := hM (position a x) he.1.1
    constructor
    · rw [← coord_position]
      exact he.2.2.1.trans hwb
    · intro k
      rw [← coord_position]
      fin_cases k
      · exact (Complex.abs_re_le_norm _).trans hn
      · exact (Complex.abs_im_le_norm _).trans hn
  · intro x hx₀ y hy hxy
    rw [← coord_position]
    have hc (k : Fin 2) : |coord (position a x) k-coord (position a y) k| ≤ d := by
      rw [coord_position,coord_position]
      exact (site_distance k.succ).trans hxy
    exact (line_near g hw hwd hwb hd (mem_lineRecord.mp hy).2 hc).imp
      (fun h => mem_retained.mpr (mem_sites.mpr ⟨hx₀,h⟩)) id

theorem corner_diameter (hd : 0 ≤ d) {i : Corner g}
    (hx : x ∈ cornerRecord a g w d hD i) (hy : y ∈ cornerRecord a g w d hD i) :
    a.val*‖x-y‖ ≤ 8*d := by
  have h₀x := flat_missing a g w hD x (mem_cornerRecord.mp hx).1
  have h₀y := flat_missing a g w hD y (mem_cornerRecord.mp hy).1
  have hc (q : Fin 2) : |location a x q.succ-location a y q.succ| ≤ 4*d := by
    rw [← coord_position,← coord_position]
    obtain ⟨hxl,hxu⟩ := abs_le.mp ((mem_cornerRecord.mp hx).2.2 q)
    obtain ⟨hyl,hyu⟩ := abs_le.mp ((mem_cornerRecord.mp hy).2.2 q)
    exact abs_le.mpr ⟨by linarith only [hxl,hyu],by linarith only [hyl,hxu]⟩
  rw [mul_comm,← le_div_iff₀ a.property]
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (mul_nonneg (by norm_num) hd) a.property.le)).mpr
    fun k => ?_
  rw [Int.norm_eq_abs,Pi.sub_apply,Int.cast_sub,le_div_iff₀ a.property,mul_comm]
  have he (q : Fin 2) : a.val*|(x q.succ:ℝ)-y q.succ| ≤ 4*d := by
    simpa only [location,← mul_sub,abs_mul,abs_of_pos a.property] using hc q
  fin_cases k
  · simpa [h₀x,h₀y] using (show 0 ≤ 8*d from mul_nonneg (by norm_num) hd)
  · exact (he 0).trans (by linarith only [hd])
  · exact (he 1).trans (by linarith only [hd])

/-- Reading the omitted grid lines and corners produces vanishing
prediction gain for tests at a fixed positive physical time. -/
theorem gap {ν : ProbabilityMeasure (SpinConfiguration 2)} {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (ha : Vanishing a)
    (hD : Bornology.IsBounded D) (g : Cover D) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop, ∀ K : Finset Site,
      (∀ y ∈ K, s ≤ (a i).val*(y 0:ℝ)) →
      ∀ F : SpinConfiguration 2 → ℝ, Test F 1 → DependsOn F (K : Set Site) →
      (∫ σ, (ν.toMeasure[F | Cell.information (sites (a i) (patch g w) ∪ sites (a i) D)] σ -
        ν.toMeasure[F | Cell.information (sites (a i) (patch g w))] σ)^2 ∂ν.toMeasure) ≤ ε := by
  classical
  obtain ⟨C,hC⟩ := hD.exists_norm_le
  let M := max 0 C
  have hM : ∀ z ∈ D, ‖z‖ ≤ M := fun z hz => (hC z hz).trans (le_max_right _ _)
  obtain ⟨d₀,hd₀,h⟩ := Slit.gap hν ha (I := Line g) (H := Corner g)
    (le_max_left 0 C) hs hε
  let d := min d₀ g.side / 8
  have hd : 0 < d := div_pos (lt_min hd₀ g.side_pos) (by norm_num)
  have hd₁ : d < d₀ := by
    dsimp only [d]
    linarith only [min_le_left d₀ g.side,hd₀]
  have hd₂ : 4*d < g.side := by
    dsimp only [d]
    linarith only [min_le_right d₀ g.side,g.side_pos]
  obtain ⟨b,hb,hgap⟩ := h d ⟨hd,hd₁⟩
  have ht : Tendsto (fun w : ℝ => w) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hw₀ : ∀ᶠ w : ℝ in 𝓝[>] 0, 0 < w := self_mem_nhdsWithin
  filter_upwards [hw₀,ht.eventually_le_const hd,ht.eventually_le_const hb] with w hw hwd hwb
  filter_upwards [hgap] with i hi
  intro K hK F hF hdep
  let J := retained (a i) g w
  let P := missing (a i) g w hD
  have hsep (x : Site) (hx : x ∈ P) (y : Site) (hy : y ∈ K) : s ≤ (a i).val*‖x-y‖ := by
    have hx₀ := flat_missing (a i) g w hD x hx
    have hz : location (a i) x 0 = 0 := by simp [location,hx₀]
    have hpos : 0 ≤ location (a i) y 0 := hs.le.trans (hK y hy)
    calc
      s ≤ location (a i) y 0 := hK y hy
      _ = |location (a i) x 0-location (a i) y 0| := by
        rw [hz,zero_sub,abs_neg,abs_of_nonneg hpos]
      _ ≤ _ := site_distance 0
  have h := hi J K P (lineRecord (a i) g w d hD) (cornerRecord (a i) g w d hD)
    (flat_retained (a i) g w) (flat_missing (a i) g w hD)
    (record_split (a i) g hD (by linarith only [hwd,hd])) hsep
    (line_geometry hM hw.le hwd hwb hd₂) (fun j x hx y hy => corner_diameter hd.le hx hy)
    F hF hdep
  have hJ : (J : Set Site) = sites (a i) (patch g w) := Set.ext fun _ => mem_retained
  have hP : (P : Set Site) = sites (a i) D \ sites (a i) (patch g w) :=
    Set.ext fun _ => mem_missing
  rw [Recovery.Plane.Seam.gap,hJ,hP,Set.union_sdiff_self] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior.Grid
end
