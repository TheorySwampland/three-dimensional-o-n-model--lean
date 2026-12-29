module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Parameter.Accuracy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Seam.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Extraction

/-! One grid enlargement makes the removed seams small on the full
vacuum for every admissible side length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Parameter

open Critical Filter MeasureTheory Set StatisticalMechanics UniqueCFT.Entropy Loop.Time.Light
open Equator.Plane (block place)
open Equator.Plane.Bridge (Config)
open Equator.Plane.Bridge.Bits (table)
open NonGaussian (betaChi)
open Recovery.Plane (Realization Transports)
open Recovery.Plane.Contact (exceptional)
open Recovery.Plane.Contact.Interior (Expands)
open Recovery.Plane.Footprint (J)
open Recovery.Separation.Transfer (Square)
open Recovery.Strong.Mesh (field)
open Redraw (flag)
open scoped Topology

variable {K E : Set ℂ} (g : Collar K E)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Realization ρ ν.toMeasure μ π G (fun n => field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} {V : Ultrafilter Index} (hU : (U : Filter ℕ) ≤ atTop)
    (hV : (V : Filter Index) ≤ mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hi : Expands r) {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1)
    (hreg : ∀ i : Domain, w ∉ exceptional μ (g.region i))

private theorem seen_le_face (A : Set Sweep.Site) : Entry.Reveal.seen A ≤ Recovery.Plane.face :=
  CenterPlane.observed_mono (fun _ hx => by
    obtain ⟨x,_,rfl⟩ := hx
    rfl)

include r hν hS ha hl hn hU hV ht he hi hw hreg in
set_option maxHeartbeats 500000 in
theorem Collar.seam_accuracy (hBD : g.B w ⊆ g.D w) {k : ℕ → ℕ}
    (hk : Transports ρ ν.toMeasure μ π G (fun n => table (block (k n) (g.exteriorSites t w n)))
      (J μ (g.D w \ g.B w)))
    (h : Rows.Extraction ρ ν π G (sites t alignedPose (g.B w)) (sites t alignedPose (g.D w)) k)
    {ε : ℝ} (hε : 0 < ε) :
    let hbig := Outer.sites_mono (g.D_window w) hBD t alignedPose
    let Ω := Ultra.vector V Wave.state
    ∃ u ∈ Ioo w 1, ∀ m : ℕ, let s := (g.bufferCover u m).cells
      tiles (side m) 0 s ⊆ g.B w →
      ∀ᶠ n : ℕ in atTop, ∃ hsmall : ∀ i,
        sites t alignedPose (tiles (side m) (width n w) s) i ⊆ sites t alignedPose (g.D w) i,
        ‖(Rows.referenceTable ν hbig k).read V Ω - (Rows.referenceTable ν hsmall k).read V Ω‖ ^ 2 ≤ ε := by
  let A := sites t alignedPose (g.B w)
  let P := sites t alignedPose (g.D w)
  let hAP := Outer.sites_mono (g.D_window w) hBD t alignedPose
  let η := ε/16
  have hη : 0 < η := by positivity
  obtain ⟨I,fi,di,L,b,hL,hs,hprice⟩ := h η hη
  let f (j : I) (i : ℕ) (σ : Config) := flag j (b i (Entry.head (A i) (P i) (k i) σ))
  let X (j : I) (φ : Field 2) := flag j (L φ)
  have hfm (j : I) (i : ℕ) : Measurable[Recovery.Plane.face] (f j i) :=
    (measurable_of_countable (flag j ∘ b i)).comp
      ((Entry.measurable_head_seen (hAP i) (k i)).mono (seen_le_face _) le_rfl)
  have hf₁ (j : I) (i : ℕ) (σ : Config) : |f j i σ| ≤ 1 := by
    simp only [f,flag]
    split_ifs <;> simp
  have hf (j : I) (i : ℕ) : MemLp (f j i) 2 ν.toMeasure :=
    MemLp.of_bound ((hfm j i).mono Recovery.Plane.face_le le_rfl).aestronglyMeasurable 1
      (.of_forall fun σ => by simpa only [Real.norm_eq_abs] using hf₁ j i σ)
  have hX (j : I) : MemLp (X j) 2 μ.toMeasure := by
    have hm : Measurable (X j) := Measurable.ite (hL j) measurable_const measurable_const
    refine MemLp.of_bound hm.aestronglyMeasurable 1 (.of_forall fun φ => ?_)
    simp only [X,flag]
    split_ifs <;> simp
  let C := (Fintype.card I : ℝ)^2 + 1
  let δ := ε / (4 * C)
  have hC : 0 < C := by positivity
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hbudget : 8*η + 2*(Fintype.card I : ℝ)^2*δ ≤ ε := by
    calc
      _ ≤ 8*η + 2*C*δ := by
        apply add_le_add le_rfl
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) zero_le_two) hδ.le
      _ = _ := by
        dsimp [η,δ]
        field_simp [hC.ne']
        ring
  obtain ⟨u,hu,_,_,_,hgrid⟩ := g.grid_accuracy r hν hS ha hl hn ht he hi hw hreg hk
    (b := f) (X := X) hf hX hs hfm hf₁ hw.2 hδ
  refine ⟨u,hu,?_⟩
  intro m s hfit
  filter_upwards [hgrid m hfit] with n hgrid_n
  let B := tiles (side m) (width n w) s
  have hB : Sweep.Window B := tiles_window _ _ _
  have hBA : B ⊆ g.B w := (tiles_subset_zero m (width_pos n w).le s).trans hfit
  let hBA' := Outer.sites_mono (g.B_window w) hBA t alignedPose
  have hB' := congrFun (aligned_diff (g.D_window w) hB t)
  have hA' := congrFun (aligned_diff (g.D_window w) (g.B_window w) t)
  have hseam := Rows.seam_vacuum hν hU hV hBA' hAP hprice (δ := δ) (fun j => ?_)
  · refine ⟨fun i => (hBA' i).trans (hAP i),?_⟩
    rw [norm_sub_rev]
    exact hseam.trans hbudget
  · filter_upwards [hgrid_n] with i hi
    have hg := hi j
    rw [hB' i,show g.exteriorSites t w i = P i \ A i from hA' i] at hg
    exact hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Parameter
end
