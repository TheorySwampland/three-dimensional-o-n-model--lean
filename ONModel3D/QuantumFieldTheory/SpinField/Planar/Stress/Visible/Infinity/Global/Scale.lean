module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Global.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.UnitShell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Special

/-! # From a physical annulus to the unit shell -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor.Global

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

section

open Sphere (Reading)
open scoped Classical

variable {m : ℕ} {l : Fin m → Fin 2} {y : Config 2 m} {T : Moving} {F : Reading}
    {x p : Point 2} {r R Δ : ℝ} {g k : RealTest} {a : Fin 3}

open WardFlux (specialField specialFrame jac_special)

theorem unit_eq : ⇑(window 0 zero_lt_one) = Visitor.cutoff := by
  funext u
  simp [window_apply, scaled]

theorem partial_pulse (a i j : Fin 3) (u : Point 2) :
    fderiv ℝ (pulse a j) u (axis i) =
      Visitor.cutoff u * (specialFrame u a j i + if j = i then 2 * u a else 0) +
        specialField u a j * wardPartial ℝ i (window 0 zero_lt_one) u := by
  have he := jac_special a u j i
  unfold WardFlux.jac at he
  change fderiv ℝ (fun z => Visitor.cutoff z * specialField z a j) u (axis i) = _
  rw [fderiv_fun_mul (cutoff_smooth.differentiable (by simp) u)
    (special_analytic a j u).differentiableAt,wardPartial_apply,unit_eq]
  simp only [add_apply,smul_apply,smul_eq_mul,he]
  rfl

theorem pulse_trace (a : Fin 3) (u : Point 2) :
    strain (pulse a) u = traction (window 0 zero_lt_one) a u +
      (Visitor.cutoff u * (2*u a)) • (1 : Tensor) := by
  ext i j
  have hs : specialFrame u a j i = -specialFrame u a i j :=
    congrArg (fun M : Tensor => M i j) (WardFlux.Chart.specialFrame_skew a u)
  simp only [strain,Matrix.of_apply,← show ∀ i, axis (d := 2) i = Pi.single i 1
    from fun _ => rfl,partial_pulse,Matrix.add_apply,traction,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply,hs]
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    ring
  simp only [ite_eq_right hij,ite_eq_right (Ne.symm hij)]
  ring

theorem partial_window (hr : 0 < r) (u : Point 2) (i : Fin 3) :
    r * wardPartial ℝ i (window 0 hr) (r • u) =
      wardPartial ℝ i (window 0 zero_lt_one) u := by
  let H := fun z : Point 2 => r • z
  have hh : HasFDerivAt H (r • ContinuousLinearMap.id ℝ (Point 2)) u :=
    (hasFDerivAt_id (𝕜 := ℝ) u).const_smul r
  have he : ⇑(window 0 hr) ∘ H = ⇑(window 0 zero_lt_one) := by
    rw [unit_eq]
    funext z
    simp only [Function.comp_apply,H,window_apply,scaled,sub_zero,inv_smul_smul₀ hr.ne']
  have hv := ((window 0 hr).differentiableAt (x := H u)).hasFDerivAt.comp u hh
  rw [he] at hv
  rw [wardPartial_apply,wardPartial_apply,hv.fderiv,ContinuousLinearMap.comp_apply,
    smul_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]

theorem special_scale (hr : 0 < r) (u : Point 2) (a j : Fin 3) :
    specialField (r • u) a j = r^2 * specialField u a j := by
  simp only [specialField, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Geometry.radius_smul hr.le]
  ring

theorem traction_scale (hr : 0 < r) (u : Point 2) (a : Fin 3) :
    traction (window 0 hr) a (r • u) = r • traction (window 0 zero_lt_one) a u := by
  ext i j
  simp only [traction,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,special_scale hr,
    ← partial_window hr]
  ring

theorem scaled_pair (hT : Regular T) (l : Fin m → Fin 2)
    (hy : Function.Injective (withCenter y)) (a : Fin 3)
    (hr : 0 < r) (he : ClearShell y r) {u : Point 2} (hu : u ∈ unitShell) :
    T m (traction (window 0 hr) a (r • u)) l (r • u) y =
      r * T m (strain (pulse a) u) l (r • u) y := by
  have hi := he.separated hy hr hu
  obtain ⟨L,hL⟩ := hT.linear l _ _ hi
  have hz : L 1 = 0 := (hL 1 Matrix.isSymm_one).symm.trans (hT.trace l _ _ hi)
  rw [hL _ (traction_symm ..),hL _ (strain_symm ..),pulse_trace,traction_scale hr,
    map_smul,map_add,map_smul,hz,smul_zero,add_zero,smul_eq_mul]

end

section

open Sphere (Reading)
open scoped Classical

variable {m : ℕ} {l : Fin m → Fin 2} {y : Config 2 m} {T : Moving} {F : Reading}
    {x p : Point 2} {r R Δ : ℝ} {g k : RealTest} {a : Fin 3}

theorem off_shell (hr : 0 < r) (a : Fin 3) {u : Point 2} (hu : u ∉ unitShell) :
    traction (window 0 hr) a (r • u) = 0 := by
  apply traction_zero
  by_cases hh : radius u < 1
  · exact outside_rim (window_one hr (by
      rw [sub_zero,Geometry.radius_smul hr.le]
      exact mul_lt_of_lt_one_right hr hh))
  have ht : 2 < radius u := lt_of_not_ge (fun e => hu ⟨not_lt.mp hh,e⟩)
  exact outside_rim (window_zero hr (by
    rw [sub_zero,Geometry.radius_smul hr.le,mul_comm 2]
    exact mul_lt_mul_of_pos_left ht hr))

theorem local_shell (hT : Regular T) (l : Fin m → Fin 2)
    (hy : Function.Injective (withCenter y)) (a : Fin 3)
    (hr : 0 < r) (he : ClearShell y r) :
    localFlux T l y (window 0 hr) a =
      r^4 * ∫ u in unitShell, T m (strain (pulse a) u) l (r • u) y := by
  let f := fun u => r^3 * T m (traction (window 0 hr) a (r • u)) l (r • u) y
  have hz (u) (hu : u ∉ unitShell) : f u = 0 := by
    unfold f
    rw [off_shell hr a hu,hT.zero,mul_zero]
  unfold localFlux
  rw [WardFlux.integral_scale_shift _ 0 hr, ← integral_const_mul]
  simp only [zero_add]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm.trans ?_
  apply setIntegral_congr_fun compact_unitShell.measurableSet
  intro u hu
  unfold f
  rw [scaled_pair hT l hy a hr he hu]
  ring

def Vanishes (T : Moving) : Prop :=
  ∀ {m : ℕ} (l : Fin m → Fin 2) {y : Config 2 m}, Function.Injective (withCenter y) →
    ∀ b : Point 2, Tendsto (fun r : ℝ => r^4 * ∫ u in unitShell,
      T m (strain (field b) u) l (r • u) y) atTop (𝓝 0)

theorem axis_field (a : Fin 3) : field (axis a) = pulse a := by
  funext j
  simp [field,axis,Pi.single_apply]

theorem axis_flux (h : Law punctured Δ F T) (hT : Regular T) (hfar : Vanishes T)
    (l : Fin m → Fin 2) (hy : Function.Injective (withCenter y)) (a : Fin 3)
    (hr : 0 < r) (he : ClearShell y r) :
    (∑ i, if 2*r < radius (y i) then legAction Δ (F m l) y i a else 0) =
      -(r^4 * ∫ u in unitShell, T m (strain (pulse a) u) l (r • u) y) := by
  have hv := hfar l hy (axis a)
  rw [axis_field] at hv
  have hh := hv.sub_const (r^4 * ∫ u in unitShell, T m (strain (pulse a) u) l (r • u) y)
  rw [zero_sub] at hh
  refine tendsto_nhds_unique tendsto_const_nhds (hh.congr' ?_)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    eventually_all.mpr (fun i => eventually_gt_atTop (radius (y i)))] with R hR hlarge
  have hR' : ClearShell y R := fun i => .inl (hlarge i)
  simpa only [local_shell hT l hy a hr he,local_shell hT l hy a hR hR'] using
    balance h hT l hy a hr he hR hlarge

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor.Global
end
