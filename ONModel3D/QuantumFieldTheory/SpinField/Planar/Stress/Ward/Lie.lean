module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Vector

/-! A divergence-free vector tested against a cutoff gradient. Its
infinitesimal transport is the divergence of an antisymmetric tensor, whose
flux vanishes by a single integration by parts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff

namespace WardFlux

open QFTInfra.CFT
open Fixed.Construction.Response (transpose_integrable integrable_weight)

abbrev Column := Fin 3 → Point 2 → ℝ

def flux (c : Column) : ℝ := -(∫ u, ∑ a, normal a u * c a u)

def RegularColumn (c : Column) : Prop :=
  ∀ a, ∀ u ∈ transition, ContDiffAt ℝ ∞ (c a) u

def ClosedColumn (c : Column) : Prop :=
  ∀ u ∈ transition, (∑ a, fderiv ℝ (c a) u (axis a)) = 0

def jac (v : Point 2 → Point 2) (u : Point 2) (a b : Fin 3) : ℝ :=
  fderiv ℝ (fun z => v z a) u (axis b)

def transport (v : Point 2 → Point 2) (c : Column) : Column :=
  fun a u => fderiv ℝ (c a) u (v u) + (∑ b, jac v u b b) * c a u -
    ∑ b, jac v u a b * c b u

def wedge (v : Point 2 → Point 2) (c : Column) (a b : Fin 3) (u : Point 2) : ℝ :=
  v u b * c a u - v u a * c b u

variable {v : Point 2 → Point 2} {c : Column} {u : Point 2}

theorem wedge_smooth (hv : ContDiff ℝ ∞ v) (hc : RegularColumn c)
    (hu : u ∈ transition) (a b : Fin 3) :
    ContDiffAt ℝ ∞ (wedge v c a b) u :=
  (((contDiff_pi.mp hv b).contDiffAt).mul (hc a u hu)).sub
    (((contDiff_pi.mp hv a).contDiffAt).mul (hc b u hu))

theorem transport_eq (hv : ContDiff ℝ ∞ v) (hc : RegularColumn c)
    (hd : ClosedColumn c) (hu : u ∈ transition) (a : Fin 3) :
    transport v c a u = ∑ b, fderiv ℝ (wedge v c a b) u (axis b) := by
  have hv' (b : Fin 3) : DifferentiableAt ℝ (fun z => v z b) u :=
    (contDiff_pi.mp hv b).differentiable (by simp) u
  have hc' (b : Fin 3) := (hc b u hu).differentiableAt (by simp)
  have he (b : Fin 3) :
      fderiv ℝ (wedge v c a b) u (axis b) =
        (v u b * fderiv ℝ (c a) u (axis b) + jac v u b b * c a u) -
        (v u a * fderiv ℝ (c b) u (axis b) + jac v u a b * c b u) := by
    have h₁ := (hv' b).hasFDerivAt.fun_mul (hc' a).hasFDerivAt
    have h₂ := (hv' a).hasFDerivAt.fun_mul (hc' b).hasFDerivAt
    unfold wedge
    rw [(h₁.fun_sub h₂).fderiv]
    simp only [jac, sub_apply, add_apply, smul_apply, smul_eq_mul]
    ring
  have hsum : (∑ b, v u b * fderiv ℝ (c a) u (axis b)) = fderiv ℝ (c a) u (v u) :=
    ward_directional _ _
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum,
    ← Finset.mul_sum, ← Finset.sum_mul, hd u hu, mul_zero, zero_add, transport]

theorem normal_symm (u : Point 2) (a b : Fin 3) :
    fderiv ℝ (normal a) u (axis b) = fderiv ℝ (normal b) u (axis a) := by
  have h := (mask_smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) u
  have he (i j : Fin 3) : fderiv ℝ (normal i) u (axis j) =
      fderiv ℝ (fderiv ℝ mask) u (axis j) (axis i) := by
    have hd := h.hasFDerivAt.clm_apply (hasFDerivAt_const (axis (d := 2) i) u)
    unfold normal
    rw [hd.fderiv]
    simp
  rw [he, he]
  exact (mask_smooth.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

theorem normal_zero (hu : u ∉ transition) (a : Fin 3) : normal a u = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hu (normal_support a h)

theorem flux_congr {d : Column} (he : ∀ a, ∀ u ∈ transition, c a u = d a u) :
    flux c = flux d := by
  refine congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun z =>
    Finset.sum_congr rfl fun a _ => ?_))
  by_cases hz : z ∈ transition
  · rw [he a z hz]
  rw [normal_zero hz, zero_mul, zero_mul]

theorem flux_transport (hv : ContDiff ℝ ∞ v) (hc : RegularColumn c)
    (hd : ClosedColumn c) : flux (transport v c) = 0 := by
  have ht (a b : Fin 3) := transpose_integrable (F := wedge v c a b)
    (axis (d := 2) b) (normal_smooth a) (normal_compact a)
    (fun _ h => wedge_smooth hv hc (normal_support a h) a b)
  have he (z : Point 2) (a : Fin 3) : normal a z * transport v c a z =
      ∑ b, fderiv ℝ (wedge v c a b) z (axis b) * normal a z := by
    by_cases hz : z ∈ transition
    · rw [transport_eq hv hc hd hz, mul_comm, Finset.sum_mul]
    simp only [normal_zero hz, zero_mul, mul_zero, Finset.sum_const_zero]
  simp only [flux, he]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => (ht a b).2.1)),
    ← Finset.sum_neg_distrib]
  simp only [integral_finsetSum _ (fun b _ => (ht _ b).2.1), ← Finset.sum_neg_distrib,
    ← (ht _ _).2.2]
  let J (a b : Fin 3) := ∫ z, wedge v c a b z * fderiv ℝ (normal a) z (axis b)
  have hswap (a b : Fin 3) : J a b = -J b a := by
    unfold J
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [normal_symm z a b, wedge, wedge]
    ring
  change (∑ a, ∑ b, J a b) = 0
  have hz : (∑ a, ∑ b, J a b) = -(∑ a, ∑ b, J a b) := by
    conv_rhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hswap a b
  linarith only [hz]

def Admissible (c : Column) : Prop := ∀ a, ∀ u ∈ transition, ContinuousAt (c a) u

theorem RegularColumn.admissible (hc : RegularColumn c) : Admissible c :=
  fun a z hz => (hc a z hz).continuousAt

theorem Admissible.integrable (hc : Admissible c) :
    Integrable (fun z => ∑ a, normal a z * c a z) := by
  refine integrable_finsetSum _ fun a _ => ?_
  simp_rw [mul_comm (normal a _)]
  exact integrable_weight (normal_smooth a).continuous (normal_compact a)
    fun z hz => hc a z (normal_support a hz)

theorem Admissible.sub {d : Column} (hc : Admissible c) (hd : Admissible d) :
    Admissible (fun a z => c a z - d a z) :=
  fun a z hz => (hc a z hz).sub (hd a z hz)

theorem Admissible.add {d : Column} (hc : Admissible c) (hd : Admissible d) :
    Admissible (fun a z => c a z + d a z) :=
  fun a z hz => (hc a z hz).add (hd a z hz)

theorem Admissible.scale (hc : Admissible c) {w : Point 2 → ℝ} (hw : Continuous w) :
    Admissible (fun a z => w z * c a z) :=
  fun a z hz => hw.continuousAt.mul (hc a z hz)

theorem flux_sub {d : Column} (hc : Admissible c) (hd : Admissible d) :
    flux (fun a z => c a z - d a z) = flux c - flux d := by
  simp only [flux, mul_sub, Finset.sum_sub_distrib, integral_sub hc.integrable hd.integrable]
  ring

theorem flux_add {d : Column} (hc : Admissible c) (hd : Admissible d) :
    flux (fun a z => c a z + d a z) = flux c + flux d := by
  simp only [flux, mul_add, Finset.sum_add_distrib, integral_add hc.integrable hd.integrable,
    neg_add]

theorem flux_const (c : Column) (r : ℝ) : flux (fun a z => r * c a z) = r * flux c := by
  simp only [flux, mul_left_comm _ r, ← Finset.mul_sum, integral_const_mul, mul_neg]

theorem flux_of_transport {d e : Column} (hv : ContDiff ℝ ∞ v) (hc : RegularColumn c)
    (hd : ClosedColumn c) (hd' : Admissible d) (he : Admissible e)
    (h : ∀ a, ∀ z ∈ transition, d a z = transport v c a z + e a z) :
    flux d = flux e := by
  rw [← sub_eq_zero, ← flux_sub hd' he,
    flux_congr (d := transport v c) (fun a z hz => sub_eq_of_eq_add (h a z hz)),
    flux_transport hv hc hd]

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
