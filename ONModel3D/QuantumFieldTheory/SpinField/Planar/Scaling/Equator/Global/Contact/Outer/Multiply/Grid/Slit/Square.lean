module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Slit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Slit.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Grid.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Space
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Thin inner grid lines have vanishing prediction gain when the record
already reads an arbitrary finite subset of the exterior of the squares. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Slit

open Critical Filter Finset MeasureTheory Set StatisticalMechanics
open Loop.Time.Lower.Contact (squareUnion squareUnion_window)
open Recovery (location)
open Recovery.Plane.Footprint.Exterior.Grid (sites position mem_sites coord_position)
open Recovery.Plane.Hole.Rectangle (coord)
open NonGaussian (betaChi)
open Arm.Opening.Guard (Flat)
open Prior.Square (coordinate_norm)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Gap.Report (Test)
open scoped Topology

/-- It suffices to avoid each explicit square boundary coordinate. -/
theorem avoidsFaces_of_face {C : Fin 2 → Finset ℝ} {S : Finset ℂ} {r : ℝ}
    (h : ∀ z ∈ S, ∀ q b, face z r q b ∉ C q) : AvoidsFaces C S r := by
  intro q c hc hf
  obtain ⟨⟨z,b⟩,hz,rfl⟩ := Finset.mem_image.mp hf
  exact h z (Finset.mem_product.mp hz).1 q b hc

private theorem margin_event {u v : ℝ} (h : u ≠ v) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, 3*d ≤ |u-v| := by
  have ht : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [ht.eventually_le_const (div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (by norm_num : (0:ℝ)<3))]
    with d hd
  linarith only [hd]

private theorem line_margin {C : Fin 2 → Finset ℝ} :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ j k : Line C, j ≠ k → j.1 = k.1 →
      3*d ≤ |j.2.val-k.2.val| := by
  classical
  refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
  by_cases h : j ≠ k ∧ j.1 = k.1
  · have hne : j.2.val ≠ k.2.val := by
      intro he
      obtain ⟨q,c⟩ := j
      obtain ⟨p,c'⟩ := k
      obtain ⟨hn,hq⟩ := h
      change q = p at hq
      subst p
      exact hn (congrArg (Sigma.mk q) (Subtype.ext he))
    exact (margin_event hne).mono (fun _ hd _ _ => hd)
  · exact .of_forall fun _ hne he => (h ⟨hne,he⟩).elim

private theorem face_margin {C : Fin 2 → Finset ℝ} {S : Finset ℂ} {r : ℝ}
    (h : AvoidsFaces C S r) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ j : Line C, ∀ c ∈ faces S r j.1,
      3*d ≤ |j.2.val-c| := by
  classical
  refine eventually_all.mpr fun j => ?_
  have hne (c : ↥(faces S r j.1)) : j.2.val ≠ c.val := by
    intro he
    apply h j.1 j.2.val j.2.property
    rw [he]
    exact c.property
  exact (eventually_all.mpr fun c => margin_event (hne c)).mono
    (fun _ hd c hc => hd ⟨c,hc⟩)

private theorem site_distance (a : Spacing) (x y : Site) (q : Fin 3) :
    |location a x q-location a y q| ≤ a.val*‖x-y‖ := by
  have h := coordinate_norm (x-y) q
  rw [Pi.sub_apply,Int.cast_sub] at h
  change |a.val*(x q:ℝ)-a.val*(y q:ℝ)| ≤ _
  rw [← mul_sub,abs_mul,abs_of_pos a.property]
  exact mul_le_mul_of_nonneg_left h a.property.le

private theorem lattice_crossing {C : Fin 2 → Finset ℝ} {S : Finset ℂ} {r w d : ℝ}
    {a : Spacing} {x y : Site} (hd : 0 ≤ d) (hw : w ≤ d)
    (hx₀ : x 0 = 0) (hy₀ : y 0 = 0) {j : Crossing C S r}
    (hx : position a x ∈ crossing w d j) (hy : position a y ∈ crossing w d j) :
    a.val*‖x-y‖ ≤ 8*d := by
  have he (q : Fin 2) : a.val*|(x q.succ:ℝ)-y q.succ| ≤ 4*d := by
    have h := crossing_coord hd hw j hx hy q
    rw [coord_position,coord_position] at h
    simpa only [location,← mul_sub,abs_mul,abs_of_pos a.property] using h
  rw [mul_comm,← le_div_iff₀ a.property]
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (mul_nonneg (by norm_num) hd) a.property.le)).mpr
    fun k => ?_
  rw [Int.norm_eq_abs,Pi.sub_apply,Int.cast_sub,le_div_iff₀ a.property,mul_comm]
  fin_cases k
  · simpa [hx₀,hy₀] using (show 0 ≤ 8*d from mul_nonneg (by norm_num) hd)
  · exact (he 0).trans (by linarith only [hd])
  · exact (he 1).trans (by linarith only [hd])

/-- An inner grid strip contributes a vanishing squared prediction gain
when the retained sites lie outside the union of closed squares. The
tests have a uniform strictly positive physical time. -/
theorem square_gap {ν : ProbabilityMeasure (SpinConfiguration 2)} {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (ha : Vanishing a)
    {C : Fin 2 → Finset ℝ} {S : Finset ℂ} {r s ε : ℝ}
    (hface : AvoidsFaces C S r) (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop,
      ∀ J K P : Finset Site,
        (↑J : Set Site) ⊆ sites (a i) (closure (squareUnion S r))ᶜ →
        (↑P : Set Site) ⊆ sites (a i) (closure (squareUnion S r) ∩ band C w) →
        (∀ y ∈ K, s ≤ (a i).val*(y 0:ℝ)) →
        Report.Layer.cmi ν J K P ≤ ε/2 ∧
          ∀ F : SpinConfiguration 2 → ℝ, Test F 1 → DependsOn F (K : Set Site) →
            Recovery.Plane.Seam.gap ν J (P : Set Site) F ≤ ε := by
  classical
  let U := closure (squareUnion S r)
  obtain ⟨M₀,hM₀⟩ := (squareUnion_window S r).bounded.closure.exists_norm_le
  let M := max 0 M₀
  have hM {z : ℂ} (hz : z ∈ U) : ‖z‖ ≤ M := (hM₀ z hz).trans (le_max_right _ _)
  obtain ⟨d₀,hd₀,hgap⟩ :=
    gap hν ha (I := Line C) (H := Crossing C S r) (le_max_left 0 M₀) hs hε
  have ht : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,hd',hcenter,hface'⟩ :=
    (hpos.and ((ht.eventually_lt_const hd₀).and ((line_margin (C := C)).and (face_margin hface)))).exists
  obtain ⟨b,hb,hW⟩ := hgap d ⟨hd,hd'⟩
  filter_upwards [ht.eventually_le_const hd,ht.eventually_le_const hb] with w hwd hwb
  filter_upwards [hW] with i hi
  intro J K P hJ hP hK
  let A (j : Line C) := P.filter fun x => position (a i) x ∈ strip S r w d j
  let B (j : Crossing C S r) := P.filter fun x => position (a i) x ∈ crossing w d j
  have hA {j : Line C} {x : Site} :
      x ∈ A j ↔ x ∈ P ∧ position (a i) x ∈ strip S r w d j := Finset.mem_filter
  have hB {j : Crossing C S r} {x : Site} :
      x ∈ B j ↔ x ∈ P ∧ position (a i) x ∈ crossing w d j := Finset.mem_filter
  have hsplit : P = univ.biUnion A ∪ univ.biUnion B := by
    ext x
    simp only [Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and,hA,hB]
    constructor
    · intro hx
      rcases band_cover (S := S) (r := r) (d := d) (mem_sites.mp (hP hx)).2.2 with
        ⟨j,hj⟩ | ⟨j,hj⟩
      · exact Or.inl ⟨j,hx,hj⟩
      · exact Or.inr ⟨j,hx,hj⟩
    · rintro (⟨_,hx,_⟩ | ⟨_,hx,_⟩) <;> exact hx
  have hJ₀ : Flat J := fun _ hx => (mem_sites.mp (hJ hx)).1
  have hP₀ : Flat P := fun _ hx => (mem_sites.mp (hP hx)).1
  refine hi J K P A B hJ₀ hP₀ hsplit ?_ ?_ ?_ ?_ ?_
  · intro x hx y hy
    have h0 : location (a i) x 0 = 0 := by simp [location,hP₀ x hx]
    have h1 : 0 ≤ location (a i) y 0 := hs.le.trans (hK y hy)
    calc
      s ≤ location (a i) y 0 := hK y hy
      _ = |location (a i) x 0-location (a i) y 0| := by
        rw [h0,zero_sub,abs_neg,abs_of_nonneg h1]
      _ ≤ _ := site_distance (a i) x y 0
  · intro j
    refine ⟨j.1,j.2.val,fun x hx => ?_⟩
    obtain ⟨hxP,hxline⟩ := hA.mp hx
    have hb := hM (mem_sites.mp (hP hxP)).2.1
    change |location (a i) x j.1.succ-j.2.val| ≤ b ∧
      |location (a i) x (1-j.1).succ| ≤ M
    rw [← coord_position,← coord_position]
    refine ⟨hxline.1.trans hwb,?_⟩
    generalize 1-j.1 = q
    fin_cases q
    · exact (Complex.abs_re_le_norm _).trans hb
    · exact (Complex.abs_im_le_norm _).trans hb
  · intro j x hx y hy
    obtain ⟨hxP,hxs⟩ := hA.mp hx
    obtain ⟨q,hq⟩ := strip_exterior hd.le hwd (hface' j) hxs
      (mem_sites.mp (hP hxP)).2.1 (mem_sites.mp (hJ hy)).2
    rw [coord_position,coord_position] at hq
    exact hq.trans (site_distance (a i) x y q.succ)
  · intro j k hj x hx y hy
    obtain ⟨q,hq⟩ := strip_pair hwd (hcenter j k hj) (hA.mp hx).2 (hA.mp hy).2
    rw [coord_position,coord_position] at hq
    exact hq.trans (site_distance (a i) x y q.succ)
  · intro j x hx y hy
    obtain ⟨hxP,hxs⟩ := hB.mp hx
    obtain ⟨hyP,hys⟩ := hB.mp hy
    exact lattice_crossing hd.le hwd (hP₀ x hxP) (hP₀ y hyP) hxs hys

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Slit
end
