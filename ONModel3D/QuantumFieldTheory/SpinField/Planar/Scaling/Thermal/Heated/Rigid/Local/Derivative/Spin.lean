module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Axis.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Boundary

/-! A one-component test measures the primary leg. On the projected reading centered at a midpoint, it measures exactly the change of the ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {s : Sequence ν} {β C B N δ ε : ℝ} {a b x y z : Site}
    {K R r T n J k : ℕ} {l : Observable → ℝ}

open XY (evaluation)

def probe (u : Site) : Observable := fun σ => (σ u).val 0

theorem probe_continuous (u : Site) : Continuous (probe u) := by unfold probe; fun_prop

theorem probe_depends (hu : x ∈ box R) : DependsOn (probe x) (box R : Set Site) :=
  fun _ _ h => congrArg (fun v : Spin 2 => v.val 0) (h x hu)

theorem probe_high :
    ∃ H > (0:ℝ), ∀ β ∈ Set.Ioc 0 betaChi, ∀ r : ℕ, 2 ≤ r → ∀ u ∈ box r,
      high β 128 (probe u) (4*r) ≤ H * level β (4*r) := by
  obtain ⟨A,hA,ha⟩ := Infrared.Endpoint.arm_level Current.bounded_twist
  have hA' := zero_lt_one.trans_le hA
  refine ⟨A*8,by positivity,fun β hb r hr u hu => ?_⟩
  let X : ↥(box (4*r-1)) := ⟨u,Cut.box_subset (by omega) hu⟩
  have hs := (Higher.amount_aligned (r := 4*r) (q := evaluation u) (Q := evaluation X)
    hb.1.le (fun _ => rfl)).trans_eq (Dose.arm_charge β X).symm
  have hh : Dose.arm β (box (4*r-1)) u ≤ Dose.arm β (box (2*r)) u :=
    Dose.arm_antitone hb.1.le (Cut.box_subset (by omega)) (Cut.box_subset (by omega) hu)
  have hv : level β r ≤ 8 * level β (4*r) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (level_pos hb (by omega)).le)
    rw [mul_pow]
    simpa only [Nat.cast_ofNat,show (4:ℝ)^3 = 8^2 by norm_num] using
      Maximum.level_compare hb (show 1 ≤ r by omega) (show r ≤ 4*r by omega) (le_rfl : 4*r ≤ 4*r)
  have he : probe u = Rigid.part (evaluation u) 0 := by
    funext σ
    change (σ u).val 0 = (XY.point (σ u) : ℂ).re
    have h : (XY.point (σ u) : ℂ) = ((σ u).val 0 : ℂ) + (σ u).val 1 * Complex.I := rfl
    simp [h]
  rw [he,mul_assoc]
  exact (Higher.high_part _ _ _ _).trans (hs.trans (hh.trans ((arm_local hb.1.le hu).trans
    ((ha _ hb r hr).trans (mul_le_mul_of_nonneg_left hv hA'.le)))))

theorem vector_double (j : Fin 3) (r : ℕ) : vector j (2*r) = vector j r + vector j r := by
  simp [vector,two_mul,Pi.single_add]

theorem Flip.act_vector (g : Flip) (j : Fin 3) (r : ℕ) :
    g.act (vector j r) = if g j then -vector j r else vector j r := by
  funext k
  by_cases hk : k = j
  · subst k
    cases h : g j <;> simp [Flip.act,h]
  cases h : g j <;> simp [Flip.act,vector,Pi.single_eq_of_ne hk]

private theorem sum_flip (j : Fin 3) (a b : ℝ) :
    (∑ g : Flip, if g j then a else b) = 4*(a+b) := by
  let e : Equiv.Perm Flip := ⟨fun g i => !(g i),fun g i => !(g i),
    by intro g; funext i; simp,by intro g; funext i; simp⟩
  let f (g : Flip) := if g j then a else b
  have he : (∑ g, f (e g)) = ∑ g, f g := Equiv.sum_comp e f
  have h : (∑ g, f (e g)) + ∑ g, f g = 8*(a+b) := by
    rw [← Finset.sum_add_distrib]
    have hh (g : Flip) : f (e g) + f g = a+b := by
      cases hg : g j <;> simp [f,e,hg,add_comm]
    simp only [hh,Finset.sum_const,Finset.card_univ,show Fintype.card Flip = 8 by decide,
      nsmul_eq_mul,Nat.cast_ofNat]
  rw [he] at h
  change (∑ g, f g) = _
  linarith

namespace Sequence

variable {i A : ℕ}

theorem Window.base_probe (h : Window s i K A C) (z y : Site) (g : Flip) (u : Site) :
    s.baseLeg i z y g (probe u) = s.pair i (z + g.act u) y / 2 := by
  have hh := (mean_isotropic h.row).leg_spin (expect_reader h.row 1) z y (g.act u) 1
  simp only [one_mul] at hh
  exact hh

theorem Window.outer_probe (h : Window s i K A C) (z y : Site) (g : Flip) (u : Site) :
    s.outerLeg i z y g (probe u) = s.l i (cosine (dipole (z + g.act u) y)) / 2 := by
  have hi : Isotropic (s.l i) := response_isotropic h.row _ _ _
  have hh := hi.leg_spin h.read z y (g.act u) 1
  simp only [one_mul] at hh
  exact hh

def residual (s : Sequence ν) (i : ℕ) (x y : Site) (b : ℝ) :=
  s.l i (cosine (dipole x y)) - b * s.pair i x y

theorem Window.residual_eq (h : Window s i K A C) (b : ℝ)
    (hx : x ∈ box (K*s.n i)) (hy : y ∈ box (K*s.n i)) :
    s.residual i x y b = (s.ratio i x y - b) * s.pair i x y := by
  rw [residual,sub_mul,ratio,div_mul_cancel₀ _ (h.pair_pos hx hy).ne']

/-- The two spin readings have opposite signs and equal multiplicities. -/
theorem Window.balance (h : Window s i K A C) (d : Fin 3) (z y : Site) (r : ℕ) (b : ℝ) :
    s.signedLeg i z y d b (probe (vector d r)) =
      2*(s.residual i (z + vector d r) y b - s.residual i (z - vector d r) y b) := by
  let a := s.residual i (z + vector d r) y b
  let c := s.residual i (z - vector d r) y b
  refine Eq.trans (b := ∑ g : Flip, if g d then -c/2 else a/2) ?_ ?_
  · unfold signedLeg projection
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,h.base_probe,h.outer_probe,Flip.act_vector]
    cases hg : g d <;> simp [Local.sign,hg,a,c,residual,sub_eq_add_neg] <;> ring
  · rw [sum_flip]
    change _ = 2*(a-c)
    ring

theorem Window.increment (h : Window s i K A C) (d : Fin 3) (r : ℕ)
    (hx : x ∈ box (K*s.n i)) (hy : y ∈ box (K*s.n i)) (hz : z ∈ box (K*s.n i))
    {u : Site} (hu : (u = x + vector d r ∧ z = x + vector d (2*r)) ∨
      (u = x - vector d r ∧ z = x - vector d (2*r))) :
    |s.signedLeg i u y d (s.ratio i x y) (probe (vector d r))| =
      2 * |s.ratio i z y - s.ratio i x y| * s.pair i z y := by
  have he := h.residual_eq (s.ratio i x y) hx hy
  rw [sub_self,zero_mul] at he
  rw [h.balance,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc]
  have h₀ : |s.residual i z y (s.ratio i x y)| =
      |s.ratio i z y - s.ratio i x y| * s.pair i z y := by
    rw [h.residual_eq _ hz hy,abs_mul,abs_of_pos (h.pair_pos hz hy)]
  rw [← h₀]
  rcases hu with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [add_sub_cancel_right,he,sub_zero,add_assoc,← vector_double]
  · rw [sub_add_cancel,he,zero_sub,abs_neg,sub_sub,← vector_double]

end Sequence

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local
end
