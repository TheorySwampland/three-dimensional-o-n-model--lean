module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Empty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Eigen

/-! A conserved conformal charge is independent of the shape of its compact
cutoff. This identifies the dilation and rotation moments at the fixed
radial shell from the limits of the first moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff

namespace WardFlux.Single

open QFTInfra.CFT Insertion.Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B t : ℝ}

open Fixed.Gap
open Fixed.Construction.Response (integrable_weight)

variable {n k : ℕ} {y : Config 2 n} {i : Fin n} {g h : Point 2 → ℝ} {V : Point 2 → Point 2}

structure Captures (g : Point 2 → ℝ) (y : Config 2 n) (i : Fin n) : Prop where
  smooth : ContDiff ℝ ∞ g
  compact : HasCompactSupport g
  local_eq : ∀ b, g =ᶠ[𝓝 (y b)] (fun _ => if b = i then 1 else 0)

theorem Captures.gradient (hc : Captures g y i) (hy : Function.Injective y)
    (z : Point 2) (hz : z ∈ tsupport (fderiv ℝ g)) :
    Function.Injective (Fin.cons z y) := by
  refine Fin.cons_injective_iff.mpr ⟨?_,hy⟩
  rintro ⟨b,rfl⟩
  have he : fderiv ℝ g =ᶠ[𝓝 (y b)] 0 := by
    filter_upwards [(hc.local_eq b).eventuallyEq_nhds] with t ht
    rw [ht.fderiv_eq]
    simp
  exact notMem_tsupport_iff_eventuallyEq.mpr he hz

theorem Captures.difference (hc : Captures g y i) (hd : Captures h y i)
    (hy : Function.Injective y) (z : Point 2) (hz : z ∈ tsupport (g - h)) :
    Function.Injective (Fin.cons z y) := by
  refine Fin.cons_injective_iff.mpr ⟨?_,hy⟩
  rintro ⟨b,rfl⟩
  have he : g - h =ᶠ[𝓝 (y b)] 0 := by
    filter_upwards [hc.local_eq b,hd.local_eq b] with t hg hh
    rw [Pi.sub_apply, hg, hh, sub_self, Pi.zero_apply]
  exact notMem_tsupport_iff_eventuallyEq.mpr he hz

theorem captures_test {g : RealTest} {p : Point 2} {r : ℝ}
    (hs : Visitor.Inside g p r) (he : ∀ᶠ z in 𝓝 (y i), g z = 1)
    (hf : ∀ b, b ≠ i → r < radius (y b - p)) : Captures g y i := by
  refine ⟨g.smooth _, ?_, ?_⟩
  · refine (isCompact_closedBall p r).of_isClosed_subset (isClosed_tsupport _) ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (Scaling.Collision.norm_le_radius _).trans (show radius (z - p) < r from hs hz).le
  intro b
  by_cases h : b = i
  · subst b
    simp only [ite_true]
    exact he
  have hn : y b ∉ tsupport ⇑g :=
    fun hz => (hf b h).not_ge (show radius (y b - p) < r from hs hz).le
  rw [ite_eq_right h]
  exact notMem_tsupport_iff_eventuallyEq.mp hn

def bell (k : ℕ) (p z : Point 2) : ℝ := 1 - gate k p z

theorem width_size (k : ℕ) : width k = shellSize k := by
  rw [width, shellSize, one_div_pow, one_div]

theorem captures_bell (hf : ∀ b, b ≠ i → 2*width k < radius (y b - y i)) :
    Captures (bell k (y i)) y i := by
  refine ⟨contDiff_const.sub (gate_smooth _ _), ?_, ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (y i) (2*width k)) fun z hz => ?_
    by_contra hn
    have hd : ¬dist z (y i) ≤ 2*width k := mt Metric.mem_closedBall.mpr hn
    exact hz (by rw [bell, gate_one (lt_of_not_ge hd).le, sub_self])
  intro b
  by_cases h : b = i
  · subst b
    filter_upwards [gate_near k (y i)] with z hz
    rw [bell, hz, Pi.zero_apply, sub_zero, ite_eq_left rfl]
  have ht : Continuous (fun z => radius (z - y i)) :=
    Stress.Geometry.continuous_radius.comp (continuous_id.sub continuous_const)
  filter_upwards [ht.continuousAt.eventually_const_lt (hf b h)] with z hz
  rw [bell, gate, radialCut_one_of_le (by rw [← width_size]; exact hz.le),
    sub_self, ite_eq_right h]

theorem apart_bell (ha : Apart k y) (i : Fin n) : Captures (bell k (y i)) y i := by
  refine captures_bell fun b hb => ?_
  have ht := ha b i hb
  rw [dist_eq_norm] at ht
  exact (show 2*width k < ‖y b - y i‖ by linarith [width_pos k]).trans_le
    (Scaling.Collision.norm_le_radius _)

theorem interior_bell {x : Config 2 n} (hx : Good x) :
    Captures (bell 4 0) (Fin.cons 0 (inversion ∘ x)) 0 := by
  let y : Config 2 (n+1) := Fin.cons 0 (inversion ∘ x)
  have he : y 0 = 0 := rfl
  rw [show bell 4 0 = bell 4 (y 0) by rw [he]]
  refine captures_bell (y := y) (i := 0) fun b hb => ?_
  cases b using Fin.cases with
  | zero => exact (hb rfl).elim
  | succ j =>
    rw [he, sub_zero]
    exact lt_trans (by norm_num [width] : 2 * width 4 < 1)
      ((hx.word (fun _ => 0)).outside j)

theorem Fields.local_integrable (hg : Fields G) (l : Fin n → Fin 2)
    (hy : Function.Injective y) (hc : Captures g y i) (hV : ContDiff ℝ ∞ V) :
    Integrable (fun z => ∑ a, current G l y V a z * fderiv ℝ g z (axis a)) := by
  refine integrable_finsetSum _ fun a _ => integrable_weight
    ((hc.smooth.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hc.compact.fderiv_apply ℝ (axis a)) ?_
  exact fun z hz => (hg.current_smooth l (hc.gradient hy z
    (Fields.evaluation_support (axis a) hz)) hV a).continuousAt

theorem Fields.compare (hg : Fields G) (l : Fin n → Fin 2) (hy : Function.Injective y)
    (hV : ContDiff ℝ ∞ V) (hk : Killing V)
    (hc : Captures g y i) (hd : Captures h y i) :
    localCharge G l y V g = localCharge G l y V h := by
  have he := hg.local_zero l hV hk (hc.smooth.sub hd.smooth)
    (hc.compact.sub hd.compact) (hc.difference hd hy)
  rw [← sub_eq_zero, ← he, localCharge, localCharge, localCharge,
    ← integral_sub (hg.local_integrable l hy hc hV) (hg.local_integrable l hy hd hV)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [fderiv_fun_sub (hc.smooth.differentiable (by simp) z)
    (hd.smooth.differentiable (by simp) z), sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem Fields.local_modes (hg : Fields G) (l : Fin n → Fin 2)
    (hV : Continuous V)
    (hs : ∀ z ∈ tsupport (fderiv ℝ (gate k (y i))), Function.Injective (Fin.cons z y)) :
    localCharge G l y V (bell k (y i)) = ∑ b, mode G l k y i b (fun z => V z b) := by
  have hi (b : Fin 3) : Integrable (fun z => traction G l k y i b z * V z b) :=
    ((hg.traction_from_support hs l b).mul
      ((continuous_apply b).comp hV)).integrable_of_hasCompactSupport
      (traction_compact _ _ _ _ _ _).mul_right
  simp only [localCharge, mode, Finset.sum_neg_distrib, ← integral_finsetSum _ (fun b _ => hi b)]
  rw [← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have hb : fderiv ℝ (bell k (y i)) z = -fderiv ℝ (gate k (y i)) z :=
    fderiv_const_sub (f := gate k (y i)) 1
  simp only [hb, neg_apply, mul_neg, Finset.sum_neg_distrib, current,
    traction, Finset.sum_mul, axis]
  rw [Finset.sum_comm]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring)

theorem Fields.extract (hg : Fields G) (l : Fin n → Fin 2)
    (hV : ContDiff ℝ ∞ V) (hk : Killing V)
    (ha : Apart k y) (hc : Captures g y i) :
    localCharge G l y V g = ∑ b, mode G l k y i b (fun z => V z b) := by
  rw [hg.compare l ha.injective hV hk hc (apart_bell ha i)]
  exact hg.local_modes l hV.continuous (fun _ hz => ha.distinct i hz)

end WardFlux.Single

namespace WardFlux.Single

open QFTInfra.CFT Insertion.Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B t : ℝ}

open Motion

variable {n k : ℕ} {x y : Config 2 n} {K₀ : Kernel 2}

theorem Killing.dilation : Killing id := by
  intro p
  refine ⟨2, fun a b => ?_⟩
  simp only [jac_id, eq_comm (a := b) (b := a)]
  split <;> norm_num

theorem Killing.rotate (a b : Fin 3) : Killing (rotateField a b) := by
  intro p
  refine ⟨0, fun c d => ?_⟩
  have ht : Motion.J a b d c = -Motion.J a b c d := by
    change (Motion.J a b).transpose c d = _
    rw [J_transpose, Matrix.neg_apply]
  simp only [jac_rotate, Matrix.neg_apply, ht, neg_neg, neg_add_cancel, ite_self]

theorem Killing.constant (v : Point 2) : Killing (fun _ => v) := by
  intro p
  exact ⟨0, by simp [jac]⟩

theorem dilation_mode (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2)
    (i : Fin n) (hy : y i = 0) (k : ℕ) :
    (∑ c, mode G l k y i c (fun z => id z c)) = dilation G l i k y := by
  simp only [dilation, affine, hy, sub_zero, id_eq]

theorem rotation_mode (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2)
    (i : Fin n) (hy : y i = 0) (a b : Fin 3) (k : ℕ) :
    (∑ c, mode G l k y i c (fun z => rotateField a b z c)) = rotation G l i a b k y := by
  have he (c : Fin 3) :
      mode G l k y i c (fun z => rotateField a b z c) =
        (if c = b then affine G l i a b k y else 0) -
          (if c = a then affine G l i b a k y else 0) := by
    by_cases ha : c = a <;> by_cases hb : c = b
    · subst a
      subst b
      simp [rotateField, J_apply, mode]
    · subst a
      simp [rotateField, J_apply, axis, hb, hy, affine, mode, integral_neg]
    · subst b
      simp [rotateField, J_apply, axis, ha, hy, affine, mode]
    simp [rotateField, J_apply, axis, ha, hb, mode]
  simp only [he, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, rotation]

structure Interior (G : ScalarStressKernel 2 (Fin 2)) (K₀ : Kernel 2) (Δ : ℝ) : Prop where
  trace : ∀ {n} (i : Fin 2) (l : Fin n → Fin 2) {x : Config 2 n}, Good x →
    dilation G (Fin.cons i l) 0 4 (Fin.cons 0 (inversion ∘ x)) =
      Δ * K₀ (n+1) (Fin.cons i l) (Fin.cons 0 (inversion ∘ x))
  skew : ∀ {n} (i : Fin 2) (l : Fin n → Fin 2) {x : Config 2 n}, Good x →
    ∀ a b, rotation G (Fin.cons i l) 0 a b 4 (Fin.cons 0 (inversion ∘ x)) = 0

theorem Fields.interior (hg : Fields G) (hl : Leading G K₀ Δ) (hu : UnitControl G) :
    Interior G K₀ Δ := by
  constructor
  · intro m i l x hx
    let y : Config 2 (m+1) := Fin.cons 0 (inversion ∘ x)
    let f : Fin (m+1) → Fin 2 := Fin.cons i l
    have hy : Function.Injective y := single_distinct (u := 0) (by simp [radius]) hx
    have he : y 0 = 0 := rfl
    have h₄ := hg.local_modes (i := 0) (y := y) (k := 4) f continuous_id
      (fun z hz => double_distinct (transition_inside hz).1 (transition_inside hz).2 hx)
    rw [dilation_mode G f 0 he] at h₄
    have ht := (ShellLimit.sum fun a => hg.first hl hu f 0 a a).point y hy
    have hd : (∑ a : Fin 3, if a = a then Δ / 3 * K₀ (m+1) f y else 0) =
        Δ * K₀ (m+1) f y := by
      simp only [ite_true, Fin.sum_univ_three]
      ring
    rw [hd] at ht
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) ht
    filter_upwards [apart_at hy] with k hk
    have h := hg.extract f contDiff_id Killing.dilation hk (interior_bell hx)
    rw [dilation_mode G f 0 he] at h
    exact h₄.symm.trans h
  intro m i l x hx a b
  let y : Config 2 (m+1) := Fin.cons 0 (inversion ∘ x)
  let f : Fin (m+1) → Fin 2 := Fin.cons i l
  have hy : Function.Injective y := single_distinct (u := 0) (by simp [radius]) hx
  have he : y 0 = 0 := rfl
  have h₄ := hg.local_modes (i := 0) (y := y) (k := 4) f (rotate_smooth a b).continuous
    (fun z hz => double_distinct (transition_inside hz).1 (transition_inside hz).2 hx)
  rw [rotation_mode G f 0 he] at h₄
  have ht := ((hg.first hl hu f 0 a b).point y hy).sub ((hg.first hl hu f 0 b a).point y hy)
  simp only [eq_comm (a := b) (b := a), sub_self] at ht
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) ht
  filter_upwards [apart_at hy] with k hk
  have h := hg.extract f (rotate_smooth a b) (Killing.rotate a b) hk (interior_bell hx)
  rw [rotation_mode G f 0 he] at h
  exact h₄.symm.trans h

end WardFlux.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
