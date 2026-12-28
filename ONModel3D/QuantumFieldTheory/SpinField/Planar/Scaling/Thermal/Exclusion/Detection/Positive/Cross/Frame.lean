module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Plane

/-! Weak tests on the observed plane. A common linear realization of
the radial vectors needs only the diagonal norm limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical InnerProductSpace Topology
open Selection.Threshold (Fiber)

theorem Plane.image_eq : image Plane.rep = Plane.embed := by
  funext x
  exact Lp.ext ((Plane.rep.mem x).coeFn_toLp.trans (Plane.agrees x).symm)

theorem Plane.isometry : Isometry (image Plane.rep) := by
  rw [Plane.image_eq]
  exact Plane.embed.isometry

variable {ι : Type*} {l : Filter ι} {P : Fiber}

structure Frame (P : Fiber) (l : Filter ι) where
  lift : ι → P.E →ₗ[ℝ] Space
  norm : ∀ x, Tendsto (fun i => ‖lift i x‖) l (𝓝 ‖x‖)

namespace Frame

variable (C : Frame P l)

def test (χ : P.Charge) (i : ι) : Space := C.lift i (P.ground χ)

theorem unit (χ : P.Charge) : Tendsto (fun i => ‖C.test χ i‖) l (𝓝 1) := by
  simpa only [test,P.unit] using C.norm (P.ground χ)

theorem product (x y : P.E) :
    Tendsto (fun i => ⟪C.lift i x,C.lift i y⟫_ℝ) l (𝓝 ⟪x,y⟫_ℝ) := by
  have hp := C.norm (x+y)
  have hu := C.norm x
  have hv := C.norm y
  simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  simp only [map_add] at hp
  exact (((hp.mul hp).sub (hu.mul hu)).sub (hv.mul hv)).div_const 2

theorem pairing (χ γ : P.Charge) :
    Tendsto (fun i => ⟪C.test χ i,C.test γ i⟫_ℝ) l (𝓝 ⟪P.ground χ,P.ground γ⟫_ℝ) :=
  C.product _ _

theorem orthogonal {χ γ : P.Charge} (h : χ ≠ γ) :
    Tendsto (fun i => ⟪C.test χ i,C.test γ i⟫_ℝ) l (𝓝 0) := by
  have ht := C.pairing χ γ
  rwa [← P.pairing γ,P.other χ γ h,inner_zero_left] at ht

end Frame

section Limit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {u v w : ι → H} {a b : ℝ}

theorem inner_move (h : Tendsto (fun i => ⟪u i,w i⟫_ℝ) l (𝓝 a))
    (hd : Tendsto (fun i => dist (v i) (u i)) l (𝓝 0))
    (hw : Tendsto (fun i => ‖w i‖) l (𝓝 b)) :
    Tendsto (fun i => ⟪v i,w i⟫_ℝ) l (𝓝 a) := by
  apply h.congr_dist
  have ha := hd.mul hw
  rw [zero_mul] at ha
  refine squeeze_zero (fun _ => dist_nonneg) ?_ ha
  intro i
  rw [dist_comm,Real.dist_eq,← inner_sub_left,dist_eq_norm]
  exact abs_real_inner_le_norm ..

theorem saturation (hu : Tendsto (fun i => ‖u i‖ ^ 2) l (𝓝 (a^2)))
    (hv : Tendsto (fun i => ‖v i‖) l (𝓝 a))
    (h : Tendsto (fun i => ⟪u i,v i⟫_ℝ) l (𝓝 (a^2))) :
    Tendsto (fun i => dist (u i) (v i)) l (𝓝 0) := by
  have ht := ((hu.sub (h.const_mul 2)).add (hv.pow 2)).sqrt
  rw [show a^2-2*a^2+a^2 = 0 by ring,Real.sqrt_zero] at ht
  refine ht.congr fun i => ?_
  rw [← norm_sub_sq_real,Real.sqrt_sq (norm_nonneg _),dist_eq_norm]

theorem Frame.strong (C : Frame P l) (x : P.E) {f : ι → Space}
    (hf : Tendsto (fun i => ‖f i‖) l (𝓝 ‖x‖))
    (ht : Tendsto (fun i => ⟪f i,C.lift i x⟫_ℝ) l (𝓝 (‖x‖^2))) :
    Tendsto (fun i => dist (f i) (C.lift i x)) l (𝓝 0) :=
  saturation (hf.pow 2) (C.norm x) ht

theorem nested {κ : Type*} {m : Filter κ} {f : κ × ι → ℝ} {g : κ → ℝ}
    (hg : Tendsto g m (𝓝 a)) (hf : ∀ᶠ j in m, Tendsto (fun i => f (j,i)) l (𝓝 (g j))) :
    Tendsto f (m.curry l) (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_curry_iff.mpr ?_
  filter_upwards [hf,Metric.tendsto_nhds.mp hg _ (half_pos hε)] with j hj he
  filter_upwards [Metric.tendsto_nhds.mp hj _ (half_pos hε)] with i hi
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hi he).trans_eq (add_halves ε))

end Limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross
end
