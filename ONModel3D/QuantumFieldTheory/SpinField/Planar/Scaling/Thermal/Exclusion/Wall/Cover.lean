module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Cluster.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Cover.Single
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Separate
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-! The same near-wall upper bound as in the deletion comparison pays
the free prediction cost. Use the actual inner hole and a new exterior
cut at four times the near radius. Their normalized product has bounded
mass under the critical state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed (prediction gibbsAverage IsBoundedObservable)
open Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open Delete.Cover (first density first_ends)
open Wall.Prediction (front)
open scoped Topology

variable {Ω ι : Type*} {l : Filter ι} {p : Pair} {B K n : ℕ} {d C : ℝ}

private theorem near_support (h : Geometry p B K n) :
    neighborhood p.A ⊆ box (front B K n) := by
  rw [h.near]
  exact Critical.Activation.neighborhood_box _

private theorem separate {s : ℕ} {u v : Site} (hu : u ∈ box s) (hv : v ∈ Door.rim s) :
    (s : ℝ) ≤ ‖u - v‖ := by
  rw [norm_sub_rev]
  refine le_trans ?_ (norm_sub_norm_le v u)
  linarith only [Critical.mem_box_norm.mp hu, (Door.mem_rim.mp hv).1, Nat.cast_nonneg (α := ℝ) s]

theorem joint_cost (h : Current.BoundedTwist) :
    ∃ L > (0 : ℝ), ∀ {p : Pair} {B K n : ℕ}, Geometry p B K n →
      (∫ σ, density (first B K n) σ * density (Door.cuts (front B K n)) σ ∂vacuum) ≤ L := by
  obtain ⟨L,hL,hc⟩ := Door.factors_separated free_at_chi h (by norm_num : (0 : ℝ) ≤ 5)
  refine ⟨L^2, by positivity, ?_⟩
  intro p B K n hg
  let s := front B K n
  have hs : 1 ≤ s := Nat.succ_pos _
  let D : Bool → Finset LatticeBond := fun i => if i then first B K n else Door.cuts s
  let A : Bool → Finset Site := fun i => if i then box s else Door.rim s
  have he (i : Bool) (e : LatticeBond) (h : e ∈ D i) :
      e.1 ∈ A i ∧ target e ∈ A i := by
    cases i
    · exact Door.cuts_rim hs e h
    · obtain ⟨hx,hy⟩ := first_ends hg e h
      exact ⟨near_support hg hx, near_support hg hy⟩
  have hd (i : Bool) (u : Site) (h : u ∈ A i) : ‖u - 0‖ ≤ 5 * (s : ℝ) := by
    rw [sub_zero]
    cases i
    · exact (Door.mem_rim.mp h).2
    · exact (Critical.mem_box_norm.mp h).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))
  have ha : Pairwise fun i j => ∀ u ∈ A i, ∀ v ∈ A j, (s : ℝ) ≤ ‖u-v‖ := by
    intro i j hij u hu v hv
    cases i <;> cases j
    · exact (hij rfl).elim
    · rw [norm_sub_rev]; exact separate hv hu
    · exact separate hu hv
    · exact (hij rfl).elim
  have hh := hc Bool s (Nat.cast_pos.mpr hs) D A (fun _ => 0) he hd ha
  simpa only [Fintype.prod_bool, Fintype.card_bool, D, ite_true, Bool.false_eq_true,
    ite_false] using! hh

theorem prediction_cut (h : Geometry p B K n) :
    prediction p.X (front B K n) =
      ∫ σ, p.front σ * density (Door.cuts (front B K n)) σ ∂vacuum := by
  let s := front B K n
  have he (σ : SpinConfiguration 2) :
      gibbsAverage (box (s-1)) p.X σ = p.front σ := by
    change (∫ τ, p.X τ ∂(updateLaw betaChi (box (s-1)) σ).toMeasure) =
      resample betaChi p.A p.X σ
    rw [integral_updateLaw, h.near]
    rfl
  have hd : DependsOn p.front (box (4*s) : Set Site) :=
    p.front_depends.mono (Finset.coe_subset.mpr ((Finset.sdiff_subset.trans (near_support h)).trans
      (Critical.Cut.box_subset (Nat.le_mul_of_pos_left _ (by decide)))))
  have hi := Reverse.integral_cut_borel free_at_chi
    (IsBoundedObservable.of_continuous p.front.continuous) hd
    (H := fun _ => 1) (.of_continuous continuous_const) (fun _ _ => rfl)
  simp only [mul_one, Door.integral_factor] at hi
  change prediction p.X s = _
  rw [prediction_wall p.X.continuous.measurable]
  simp_rw [he, abs_of_nonneg (p.front_nonneg _)]
  exact hi.symm

theorem free_bound (h : Geometry p B K n) (hw : Delete.Cover p B K n d C)
    (hC : 0 ≤ C) {L : ℝ}
    (hd : (∫ σ, density (first B K n) σ * density (Door.cuts (front B K n)) σ ∂vacuum) ≤ L) :
    prediction p.X (front B K n) ≤ C * L / nearScale B K d := by
  let s := front B K n
  have hs : 1 ≤ s := Nat.succ_pos _
  have ha : DependsOn (density (Door.cuts s)) (p.A : Set Site)ᶜ := by
    refine (Door.factor_depends _ (Door.cuts_rim hs)).mono fun x hx hin => ?_
    have hx' := near_support h (subset_neighborhood _ hin)
    exact (not_lt_of_ge (separate hx' hx)) (by rw [sub_self,norm_zero]; exact Nat.cast_pos.mpr hs)
  have he := hw.first_cut (IsBoundedObservable.of_continuous (density (Door.cuts s)).continuous)
    (fun _ => (Door.factor_pos ..).le) ha
  have hp : 0 < nearScale B K d := by
    have hi := Ring.inner_pos h.collar h.size
    have hb := h.collar
    unfold nearScale
    positivity
  rw [prediction_cut h, le_div_iff₀' hp, ← integral_const_mul]
  simp_rw [← mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left hd hC)

theorem source_of_cover {n : ι → ℕ} {f : ι → Frame Ω}
    (ht : Current.BoundedTwist) (hg : ∀ᶠ i in l, Geometry (f i).pair B K (n i))
    (hC : 0 ≤ C) (hw : ∀ᶠ i in l, Delete.Cover (f i).pair B K (n i) d C)
    (hs : Tendsto (fun i => ∫ σ, (f i).pair.X σ ∂vacuum) l (𝓝 0)) :
    Source l B K n f := by
  obtain ⟨L,_,hL⟩ := joint_cost ht
  refine ⟨hs, C * L / nearScale B K d, ?_⟩
  filter_upwards [hg, hw] with i hi hi'
  exact free_bound hi hi' hC (hL hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall
