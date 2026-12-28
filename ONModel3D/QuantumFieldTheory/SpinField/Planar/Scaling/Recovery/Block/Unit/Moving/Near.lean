module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Placement.Compact

/-! When all face positions converge, every observed lattice point
is uniformly close to the limiting open domain. This also applies
to the unbounded exterior. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Unit

open Critical Filter QFTInfra.Foundation
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open scoped Topology

def Near (D : Set (Point 2)) (a : ℕ → Spacing) (A : ℕ → Set Site) : Prop :=
  ∀ d : ℝ, 0 < d → ∀ᶠ i in atTop, ∀ x ∈ A i, ∃ y ∈ D, dist (location (a i) x) y ≤ d

variable {D E : Set (Point 2)} {a : ℕ → Spacing} {A B : ℕ → Set Site}
    {e : ℕ → Site × Site} {u v : Point 2}

theorem Near.preimage (D : Set (Point 2)) (a : ℕ → Spacing) :
    Near D a (fun i => location (a i) ⁻¹' D) :=
  fun _ hd => .of_forall fun _ _ hx => ⟨_,hx,(dist_self _).trans_le hd.le⟩

theorem Near.inner (hw : ∀ j, u j < v j)
    (hu : Tendsto (fun i => location (a i) (e i).1) atTop (𝓝 u))
    (hv : Tendsto (fun i => location (a i) (e i).2) atTop (𝓝 v)) :
    Near (Placement.inside u v) a (fun i => ↑(rect (e i))) := by
  intro d hd
  filter_upwards [Placement.close hu hv hd] with i hi x hx
  have hl := (Placement.mem_physical (b := a i)).mp hx
  have h : ∀ j, max (u j) (location (a i) x j - d) <
      min (v j) (location (a i) x j + d) := by
    intro j
    rw [max_lt_iff,lt_min_iff,lt_min_iff]
    exact ⟨⟨hw j,by linarith only [hd,(hl j).1,(abs_lt.mp (hi j).1).1]⟩,
      ⟨by linarith only [hd,(hl j).2,(abs_lt.mp (hi j).2).2],by linarith only [hd]⟩⟩
  choose y h₁ h₂ using fun j => exists_between (h j)
  refine ⟨y,fun j => ⟨(max_lt_iff.mp (h₁ j)).1,(lt_min_iff.mp (h₂ j)).1⟩,
    (dist_pi_le_iff hd.le).mpr (fun j => ?_)⟩
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith only [(max_lt_iff.mp (h₁ j)).2,(lt_min_iff.mp (h₂ j)).2]

theorem Near.outer
    (hu : Tendsto (fun i => location (a i) (e i).1) atTop (𝓝 u))
    (hv : Tendsto (fun i => location (a i) (e i).2) atTop (𝓝 v)) :
    Near (Placement.outside u v) a (fun i => (↑(rect (e i)) : Set Site)ᶜ) := by
  intro d hd
  filter_upwards [Placement.close hu hv hd] with i hi x hx
  change x ∉ rect (e i) at hx
  rw [Placement.mem_physical (b := a i)] at hx
  obtain ⟨j,hj⟩ := not_forall.mp hx
  rcases not_and_or.mp hj with h|h
  · refine ⟨fun k => location (a i) x k - d,⟨j,.inl ?_⟩,
      (dist_pi_le_iff hd.le).mpr (fun k => ?_)⟩
    · linarith only [not_le.mp h,hd,(abs_lt.mp (hi j).1).2]
    simp only [Real.dist_eq,sub_sub_cancel,abs_of_pos hd,le_refl]
  refine ⟨fun k => location (a i) x k + d,⟨j,.inr ?_⟩,
    (dist_pi_le_iff hd.le).mpr (fun k => ?_)⟩
  · linarith only [not_le.mp h,hd,(abs_lt.mp (hi j).2).1]
  rw [dist_comm,Real.dist_eq,add_sub_cancel_left,abs_of_pos hd]

theorem Near.separated (h : Near D a A) (h' : Near E a B)
    {δ : ℝ} (hδ : 0 < δ) (hg : ∀ x ∈ D, ∀ y ∈ E, δ ≤ dist x y) :
    ∀ᶠ i in atTop, ∀ x ∈ A i, ∀ y ∈ B i, δ/2 ≤ (a i).val * ‖x-y‖ := by
  have hp : 0 < δ/4 := by positivity
  filter_upwards [h _ hp,h' _ hp] with i hi hj x hx y hy
  obtain ⟨p,hp₁,hp₂⟩ := hi x hx
  obtain ⟨q,hq₁,hq₂⟩ := hj y hy
  rw [← distance]
  rw [dist_comm] at hp₂
  linarith only [hg p hp₁ q hq₁,hp₂,hq₂,dist_triangle p (location (a i) x) q,
    dist_triangle (location (a i) x) (location (a i) y) q]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Unit
