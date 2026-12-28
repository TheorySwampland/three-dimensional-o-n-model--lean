module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Cone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Model.Projection

/-! Project the positive part of a genuine lattice wave. Equality
of its squared norm and its pairing with the original wave forces
the projected positive and negative parts to be orthogonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open Selection.Threshold (Fiber)
open Mixing (Projection PositivePlane Order)
open Wall (vacuum)

theorem pos_bound (v : Space) : ‖Lp.posPart v‖ ≤ ‖v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_posPart v] with σ he
  rw [he,Real.norm_of_nonneg (le_max_right _ _),Real.norm_eq_abs]
  exact max_le (le_abs_self _) (abs_nonneg _)

theorem pos_pair (v : Space) : ⟪Lp.posPart v,v⟫_ℝ = ‖Lp.posPart v‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_posPart v] with σ he
  rw [Real.inner_apply,Real.inner_apply,he]
  rcases le_total (v σ) 0 with h | h
  · rw [max_eq_right h,mul_zero,zero_mul]
  rw [max_eq_left h]

variable {ι : Type*} {l : Filter ι} {P : Fiber} {χ : P.Charge}
  {A : Frame P l} {V W : ι → Space} {x y : P.E} {B : ℝ}

theorem norm_limit (hv : Tendsto (fun i => dist (V i) (A.lift i x)) l (𝓝 0)) :
    Tendsto (fun i => ‖V i‖) l (𝓝 ‖x‖) := by
  refine (A.norm _).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hv)
  rw [dist_comm,Real.dist_eq,dist_eq_norm]
  exact abs_norm_sub_norm_le ..

theorem project_wave (hv : Tendsto (fun i => dist (V i) (A.lift i x)) l (𝓝 0)) :
    Projection A V x := fun z => inner_move (A.product _ _) hv (A.norm z)

theorem project_sub (hv : Projection A V x) (hw : Projection A W y) :
    Projection A (fun i => V i - W i) (x-y) := by
  intro z
  simp only [inner_sub_left]
  exact (hv z).sub (hw z)

theorem pos_ortho [l.NeBot] (ha : PositivePlane A) (ho : Order P χ)
    (hv : Tendsto (fun i => dist (V i) (A.lift i x)) l (𝓝 0))
    (hb : ∀ᶠ i in l, ‖V i‖ ≤ B)
    (hp : Projection A (fun i => Lp.posPart (V i)) y) :
    y ∈ P.positive ∧ y-x ∈ P.positive ∧ ⟪y,y-x⟫_ℝ = 0 := by
  have hd := hb.mono fun i hi => (pos_bound (V i)).trans hi
  have hy := Disk.Cone.positive ha ho hp hd (.of_forall fun i => by
    filter_upwards [Lp.coeFn_posPart (V i)] with σ hσ
    exact (le_max_right _ _).trans_eq hσ.symm)
  have hz : y-x ∈ P.positive := by
    apply Disk.Cone.positive ha ho (project_sub hp (project_wave hv)) (B := B+B)
    · filter_upwards [hd,hb] with i hi hj
      exact (norm_sub_le ..).trans (add_le_add hi hj)
    · refine .of_forall fun i => ?_
      filter_upwards [Lp.coeFn_posPart (V i),Lp.coeFn_sub (Lp.posPart (V i)) (V i)]
        with σ hσ he
      rw [he,Pi.sub_apply,hσ]
      exact sub_nonneg.mpr (le_max_left ..)
  have he : Tendsto (fun i => ‖Lp.posPart (V i)‖^2) l (𝓝 ⟪y,x⟫_ℝ) :=
    (Disk.Cone.evaluate hp hd hv).congr fun i => pos_pair (V i)
  have hu : 2 * ⟪y,y⟫_ℝ ≤ ⟪y,x⟫_ℝ + ‖y‖^2 := by
    refine le_of_tendsto_of_tendsto ((hp y).const_mul 2) (he.add ((A.norm y).pow 2)) ?_
    refine .of_forall fun i => ?_
    have hn := sq_nonneg ‖Lp.posPart (V i) - A.lift i y‖
    rw [norm_sub_sq_real] at hn
    linarith only [hn]
  refine ⟨hy,hz,le_antisymm ?_ ((ho.dual _).mp hy _ hz)⟩
  rw [inner_sub_right]
  rw [← real_inner_self_eq_norm_sq] at hu
  linarith only [hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block
end
