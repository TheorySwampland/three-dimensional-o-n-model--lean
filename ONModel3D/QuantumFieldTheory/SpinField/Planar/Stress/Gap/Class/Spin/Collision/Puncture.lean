module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Velocity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Chart
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A punctured family of ordinary differential equations with locally
bounded linear coefficients has a common boundary value along two paths
approaching the same parameter. Only continuity at positive times is used. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.Puncture

open Filter Set
open scoped Topology

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : ℝ → Z} {t r C : ℝ}

private theorem step (ht : 0 < t) (hr : t ≤ r) (hC : 0 ≤ C)
    (hf : ∀ s ∈ Icc t r, DifferentiableAt ℝ f s ∧ ‖deriv f s‖ ≤ C) :
    ‖f r - f t‖ ≤ C * r := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (a := t) (b := r)
    (f' := deriv f) (C := C) (fun s hs => (hf s hs).1.hasDerivAt.hasDerivWithinAt)
    (fun s hs => (hf s (Ico_subset_Icc_self hs)).2) r ⟨hr,le_rfl⟩
  exact h.trans (mul_le_mul_of_nonneg_left (sub_le_self _ ht.le) hC)

private theorem bound (ht : 0 < t) (hr : t ≤ r) (hC : 0 < C) (hδ : C*r ≤ 1/2)
    (hf : ∀ s ∈ Ioc 0 r, DifferentiableAt ℝ f s ∧ ‖deriv f s‖ ≤ C * ‖f s‖) :
    ‖f t‖ ≤ 2 * ‖f r‖ := by
  have hi {s : ℝ} (hs : s ∈ Icc t r) : s ∈ Ioc 0 r := ⟨ht.trans_le hs.1,hs.2⟩
  have hc : ContinuousOn f (Icc t r) :=
    fun _ hs => (hf _ (hi hs)).1.continuousAt.continuousWithinAt
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr) hc.norm
  have hu : ‖f r - f s‖ ≤ C * ‖f s‖ * r := by
    refine step (hi hs).1 hs.2 (by positivity) ?_
    intro v hv
    have hw : v ∈ Icc t r := ⟨hs.1.trans hv.1,hv.2⟩
    exact ⟨(hf v (hi hw)).1,(hf v (hi hw)).2.trans
      (mul_le_mul_of_nonneg_left (hmax hw) hC.le)⟩
  refine (hmax (left_mem_Icc.mpr hr)).trans ?_
  have hn := norm_sub_le (f r) (f r - f s)
  rw [sub_sub_cancel] at hn
  linarith only [hu,hn,mul_le_mul_of_nonneg_right hδ (norm_nonneg (f s))]

variable {X : Type} [TopologicalSpace X] {x : X} {F : X → ℝ → Z}

theorem common {ι : Type} {l : Filter ι} {a b : ι → X} {s : ι → ℝ} (hC : 0 < C)
    (hf : ∀ᶠ p : X × ℝ in 𝓝 (x,0), 0 < p.2 →
      ContinuousAt (fun y => F y p.2) p.1 ∧ DifferentiableAt ℝ (F p.1) p.2 ∧
        ‖deriv (F p.1) p.2‖ ≤ C * ‖F p.1 p.2‖)
    (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 x)) (hs : Tendsto s l (𝓝[>] 0)) :
    Tendsto (fun j => F (a j) (s j) - F (b j) (s j)) l (𝓝 0) := by
  rw [nhds_prod_eq] at hf
  obtain ⟨U,hU,V,hV,hd⟩ := Filter.mem_prod_iff.mp hf
  obtain ⟨δ,hδ,hV'⟩ := Metric.mem_nhds_iff.mp hV
  let r := min (δ/2) (1/2/C)
  have hr : 0 < r := by unfold r; positivity
  have hc : C*r ≤ 1/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (min_le_right ..)
  have hv {t : ℝ} (ht : t ∈ Ioc 0 r) : t ∈ V := by
    apply hV'
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1]
    exact ht.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
  have hi (y : X) (hy : y ∈ U) (t : ℝ) (ht : t ∈ Ioc 0 r) :
      ContinuousAt (fun w => F w t) y ∧ DifferentiableAt ℝ (F y) t ∧
        ‖deriv (F y) t‖ ≤ C * ‖F y t‖ :=
    hd (show (y,t) ∈ U ×ˢ V from ⟨hy,hv ht⟩) ht.1
  let D := ‖F x r‖ + 1
  have hD : 0 < D := by unfold D; positivity
  have he : ∀ᶠ y in 𝓝 x, y ∈ U ∧ ‖F y r‖ ≤ D :=
    (show ∀ᶠ y in 𝓝 x, y ∈ U from hU).and
      ((hi x (mem_of_mem_nhds hU) r ⟨hr,le_rfl⟩).1.norm.eventually_le_const
        (lt_add_one _))
  have hstep {y : X} (hy : y ∈ U ∧ ‖F y r‖ ≤ D) {t q : ℝ}
      (ht : 0 < t) (htq : t ≤ q) (hq : q ≤ r) :
      ‖F y q - F y t‖ ≤ C * (2 * D) * q := by
    refine step ht htq (by positivity) fun u hu => ?_
    have hu' : u ∈ Ioc 0 r := ⟨ht.trans_le hu.1,hu.2.trans hq⟩
    have hm := bound hu'.1 hu'.2 hC hc (fun v h => (hi y hy.1 v h).2)
    exact ⟨(hi y hy.1 u hu').2.1,(hi y hy.1 u hu').2.2.trans
      (mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left hy.2 zero_le_two)) hC.le)⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let q := min r (ε / 4 / (C * (2*D)))
  have hq : 0 < q := by unfold q; positivity
  have hq' : q ≤ r := min_le_left _ _
  have hqε : C * (2*D) * q ≤ ε/4 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < C * (2*D))).mp (min_le_right _ _)
  have hq₀ := (hi x (mem_of_mem_nhds hU) q ⟨hq,hq'⟩).1
  have hd' := (hq₀.tendsto.comp ha).sub (hq₀.tendsto.comp hb)
  rw [sub_self] at hd'
  filter_upwards [ha.eventually he,hb.eventually he,
    hs.eventually self_mem_nhdsWithin,
    (tendsto_nhdsWithin_iff.mp hs).1.eventually_le_const hq,
    Metric.tendsto_nhds.mp hd' (ε/4) (by positivity)] with j hj hk hsj hjq hv'
  change dist (F (a j) q - F (b j) q) 0 < ε/4 at hv'
  rw [dist_zero_right] at hv' ⊢
  have hl := (hstep hj hsj hjq hq').trans hqε
  have hm := (hstep hk hsj hjq hq').trans hqε
  rw [norm_sub_rev] at hl
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (F (a j) (s j)) (F (a j) q) (F (b j) (s j))
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (F (a j) q) (F (b j) q) (F (b j) (s j))
  linarith only [hε,hv',hl,hm,h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.Puncture
end

/-! A conformal flow fixing both the origin and the spectator.
For a spectator at z, the drift is a special conformal velocity
with parameter the inversion of z. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.ShellFlow

open QFTInfra.Foundation QFTInfra.CFT Stress.Geometry
open Insertion.Radial (inv_ne inv_radius inv_twice inv_continuousAt)
open Tier.Ward (Velocity)
open Filter Matrix
open scoped Topology ContDiff

variable {x z b u : Point 2} {t r : ℝ}

def drift (b x : Point 2) : Point 2 := ∑ i, b i • (Velocity.K i).field x

theorem drift_eq (b x : Point 2) :
    drift b x = radius x ^ 2 • b - (2 * (b ⬝ᵥ x)) • x := by
  funext j
  simp only [drift,Velocity.field,WardFlux.specialField,Finset.sum_apply,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul,neg_sub,mul_sub,
    Finset.sum_sub_distrib]
  congr 1
  · simp [axis,Pi.single_apply,ite_mul,mul_ite,mul_comm]
  · simp only [dotProduct,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem drift_smul (b x : Point 2) (t : ℝ) :
    drift b (t • x) = t ^ 2 • drift b x := by
  simp only [drift,Velocity.homogeneous,Velocity.degree,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm ..

def field (z : Point 2) : Point 2 → Point 2 :=
  Velocity.D.field + ∑ i, inversion z i • (Velocity.K i).field

theorem field_apply (z x : Point 2) : field z x = x + drift (inversion z) x := by
  simp only [field,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,drift]
  rfl

theorem field_center (hz : z ≠ 0) :
    field z = fun x => (-Velocity.D.field +
      ∑ i, inversion z i • (Velocity.K i).field) (x-z) := by
  funext x
  rw [field_apply]
  change _ = -(x-z) + (∑ i, inversion z i • (Velocity.K i).field) (x-z)
  rw [Finset.sum_apply]
  change _ = -(x-z) + drift (inversion z) (x-z)
  have hn := (radius_pos hz).ne'
  have he : radius (x-z)^2 = radius x^2 + radius z^2 - 2 * (z ⬝ᵥ x) := by
    rw [radius_sq,radius_sq,radius_sq,sub_dotProduct,dotProduct_sub,dotProduct_sub,
      dotProduct_comm x z]
    ring
  rw [drift_eq,drift_eq,he,inversion,smul_dotProduct,smul_dotProduct,dotProduct_sub,
    ← radius_sq z]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

def raw (u z : Point 2) (r t : ℝ) := inversion u + (t-r) • inversion z

def shift (u z : Point 2) (r t : ℝ) := inversion (raw u z r t)

def path (u z : Point 2) (r t : ℝ) := t • shift u z r t

@[simp] theorem shift_self (u z : Point 2) (r : ℝ) : shift u z r r = u := by
  simp [shift,raw,inv_twice]

@[simp] theorem path_self (u z : Point 2) (r : ℝ) : path u z r r = r • u := by
  simp [path]

theorem raw_deriv (u z : Point 2) (r t : ℝ) :
    HasDerivAt (raw u z r) (inversion z) t := by
  simpa only [one_smul] using! (((hasDerivAt_id' t).sub_const r).smul_const
    (inversion z)).const_add (inversion u)

theorem raw_sq (u z : Point 2) (r t : ℝ) :
    HasDerivAt (fun s => radius (raw u z r s)^2)
      (2 * (inversion z ⬝ᵥ raw u z r t)) t := by
  have h := hasDerivAt_pi.mp (raw_deriv u z r t)
  simp only [radius_sq,dotProduct,Finset.mul_sum]
  refine HasDerivAt.fun_sum fun i _ => ?_
  convert (h i).mul (h i) using 1
  ring

theorem shift_deriv (hr : raw u z r t ≠ 0) :
    HasDerivAt (shift u z r) (drift (inversion z) (shift u z r t)) t := by
  have hp := (radius_pos hr).ne'
  have hd := ((raw_sq u z r t).inv (pow_ne_zero 2 hp)).smul (raw_deriv u z r t)
  rw [drift_eq,shift,inv_radius hr]
  convert hd using 1 <;> try rfl
  rw [show inversion (raw u z r t) = (radius (raw u z r t) ^ 2)⁻¹ • raw u z r t from rfl,
    dotProduct_smul]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.inv_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

theorem path_deriv (hr : raw u z r t ≠ 0) :
    HasDerivAt (path u z r)
      (shift u z r t + t • drift (inversion z) (shift u z r t)) t := by
  simpa only [one_smul,add_comm] using! (hasDerivAt_id' t).smul (shift_deriv hr)

theorem path_field (u z : Point 2) (r t : ℝ) :
    field z (path u z r t) =
      t • (shift u z r t + t • drift (inversion z) (shift u z r t)) := by
  rw [field_apply,path,drift_smul,smul_add,smul_smul,pow_two]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.ShellFlow
end
