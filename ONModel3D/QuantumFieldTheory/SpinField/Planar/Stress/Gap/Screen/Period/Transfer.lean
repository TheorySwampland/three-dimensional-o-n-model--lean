module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Approximation.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Grid.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Approximation.Periodic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Compare

/-!
# From a separated periodic estimate to the infinite lattice
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period

open Filter MeasureTheory
open scoped Topology

open Critical NonGaussian Construction Construction.Displacement
open Construction.Displacement.Posterior
open Construction.Displacement.Report (wall)
open StatisticalMechanics (shift)

namespace Panel

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R s : ℕ} {A C D : ℝ}
    {a : Site → ℝ} {u : Site}


def resize (R s : ℕ) (C : ℝ) (u : Site) (a : Site → ℝ) : Observable :=
  (2*C/R) • Flow.array (2*s) 0 (fun z => (a (u+z) + a (u+z+step 0))/(2*C))

theorem resize_continuous (R s : ℕ) (C : ℝ) (u : Site) (a : Site → ℝ) :
    Continuous (resize R s C u a) :=
  continuous_const.smul (Flow.array_continuous _ _ _)

theorem resize_support (hs : 0 < s) (R : ℕ) (C : ℝ) (u : Site) (a : Site → ℝ) :
    DependsOn (resize R s C u a) (box (3*(2*s)-1) : Set Site) := by
  have haux (w : Site → ℝ) : Posterior.Local (1+2*s) (Flow.array (2*s) 0 w) :=
    Posterior.Local.sum fun _ hx => ((Flow.atom_local 0).translate hx).smul _
  exact (((haux _).smul _).mono (by omega)).depends

theorem recentered (hs : 0 < s) (hr : 32*s ≤ R) (hu : u ∈ box (3*R))
    (ha : ∀ x, x-u ∉ box s → a x = 0)
    (f : Site → ℝ) {q : Site} (hq : q ∈ box 1) :
    (∑ z ∈ box (2*s), a (u+z+q) * f (u+z)) =
      ∑ x ∈ box (4*R), a x * f (x-q) := by
  let g := fun z => u+z+q
  have hI : Set.InjOn g (box (2*s) : Set Site) :=
    fun _ _ _ _ h => add_left_cancel (add_right_cancel h)
  have H : (box (2*s)).image g ⊆ box (4*R) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact Cut.box_subset (by omega : 3*R+2*s+1 ≤ 4*R) (Displacement.add_mem (Displacement.add_mem hu hx) hq)
  rw [← Finset.sum_subset H (f := fun x => a x * f (x-q)) ?_, Finset.sum_image hI]
  · simp [g]
  intro y _ h
  have hy : y-u ∉ box s := by
    intro he
    have hn : -q ∈ box 1 := mem_box_norm.mpr ((norm_neg _).trans_le (mem_box_norm.mp hq))
    exact h (Finset.mem_image.mpr ⟨y-u + -q,
      Cut.box_subset (by omega : s+1 ≤ 2*s) (Displacement.add_mem he hn), by unfold g; abel⟩)
  rw [ha y hy, zero_mul]

theorem apply_resize (hs : 0 < s) (hr : 32*s ≤ R) (hu : u ∈ box (3*R))
    (ha : ∀ x, x-u ∉ box s → a x = 0) (hC : 0 < C) (σ : SpinConfiguration 2) :
    resize R s C u a (shift u σ) = Block R a σ := by
  have he (z : Site) : Current.bond betaChi 0 z (shift u σ) = Current.bond betaChi 0 (u+z) σ := by
    simp [Current.bond, StatisticalMechanics.Stiffness.current, shift, add_assoc]
  let f (x) := Current.bond betaChi 0 x σ
  have hg := recentered hs hr hu ha f (step_mem 0)
  have hh := recentered hs hr hu ha f (origin_mem 1)
  simp only [add_zero, sub_zero] at hh
  rw [resize, Pi.smul_apply, smul_eq_mul, Flow.array_apply, Block]
  simp only [he, mul_add, Finset.sum_add_distrib]
  dsimp only [f, step] at hg hh
  rw [← hg, ← hh, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold step
  field_simp
  ring

theorem resize_bound (ha : Smooth R C a) (hC : 0 < C) (u z : Site) :
    |(a (u+z) + a (u+z+step 0))/(2*C)| ≤ 1 := by
  rw [abs_div, abs_of_pos (by positivity : 0 < 2*C), div_le_one (by positivity), two_mul]
  exact (abs_add_le _ _).trans (add_le_add (ha.bound _) (ha.bound _))

theorem resize_second (ht : Flow.SquareAt (D*A^2) (2*s)) (hs : 0 < s)
    (hr : 32*s ≤ R) (ha : Smooth R C a) (hC : 0 < C) (hD : 0 < D) (u : Site) :
    normMoment (3*(2*s)) 2 (wall (3*(2*s)) (resize R s C u a)) ≤
      (16*C^2*D)*A^2 := by
  have hp : (0:ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hh : (s:ℝ) ≤ R := by exact_mod_cast (by omega : s ≤ R)
  rw [resize, wall_coeff, normMoment_smul, sq_abs]
  refine (mul_le_mul_of_nonneg_left (ht 0 _ (resize_bound ha hC u)) (sq_nonneg _)).trans ?_
  push_cast
  have hmul : (2:ℝ)*s ≤ 2*R := mul_le_mul_of_nonneg_left hh zero_le_two
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hmul 2) (by positivity : 0 ≤ D*A^2))
    (by positivity : 0 ≤ (2*C/R)^2)).trans_eq ?_
  field_simp
  ring

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period

open Filter MeasureTheory
open scoped Topology


open Critical NonGaussian Construction Construction.Displacement
open Construction.Displacement.Posterior
open Construction.Displacement.Report (wall)
open StatisticalMechanics (shift)
open StatisticalMechanics.LayerBridge

namespace Panel

theorem separated {s : ℕ} (hs : 0 < s) {u v : Site} (h : 128*(s:ℤ) ≤ v 0 - u 0) :
    16*(↑(3*(2*s):ℕ):ℝ) < dist u v := by
  by_contra! hm
  have hu : u-v ∈ box (96*s) := by
    rw [mem_box_norm, ← dist_eq_norm]
    exact hm.trans_eq (by push_cast; ring)
  have ht := coord_le hu 0
  rw [Pi.sub_apply] at ht
  omega

theorem triangle {P X ε A : ℝ} (hp : |P| ≤ ε/2*A^2) (he : |P-X| ≤ ε/2*A^2) :
    |X| ≤ ε*A^2 := by
  have hh := abs_sub_le X P 0
  rw [sub_zero, sub_zero, abs_sub_comm X P] at hh
  linarith only [hh, hp, he]

end Panel

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem PeriodicSmall.small (h : PeriodicSmall ν)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) : Small ν := by
  obtain ⟨D,hD,hsq⟩ := Flow.record_square hν ht
  intro k C ε hC hε
  obtain ⟨K,hK,hp⟩ := Compare.product hν ht (by positivity : 0 < ε/2)
    (by positivity : 0 < 16*C^2*D)
  let n := 3*K+16
  obtain ⟨N,A₀,hm⟩ := h k n C (ε/2) hC (by positivity)
  refine ⟨max N 1,A₀,?_⟩
  intro R hR A ha hr s hs hs' u v hu hv hd a b h₁ h₂ ha' hb'
  have hpos : 0 < R := by omega
  have hsp : 0 < s := Nat.pos_of_ne_zero (by
    intro h
    rw [h, Nat.mul_zero] at hs
    omega)
  let L := n*R
  have hLR : L = K*(3*R)+16*R := by unfold L n; ring
  have hL : 16*R ≤ L := by omega
  let _ : NeZero L := ⟨by omega⟩
  have ht' := hsq A R hr (2*s) (by omega) (by omega)
  have he := hp (3*R) (L-2) (by omega) (by omega) (Grid.chart (L := L) (by omega))
    A hr.1 (3*(2*s)) (by omega) (by omega) u v hu hv (Panel.separated hsp hd)
    (Panel.resize R s C u a) (Panel.resize R s C v b)
    (Panel.resize_continuous ..) (Panel.resize_continuous ..)
    (Panel.resize_support hsp ..) (Panel.resize_support hsp ..)
    (Panel.resize_second ht' hsp hs' h₁ hC hD u) (Panel.resize_second ht' hsp hs' h₂ hC hD v)
  dsimp only at he
  simp only [Panel.apply_resize hsp hs' hu ha' hC, Panel.apply_resize hsp hs' hv hb' hC] at he
  have hp' := hm R (by omega) L hL le_rfl A ha hr s hs hs' u v hu hv hd a b h₁ h₂ ha' hb'
  exact Panel.triangle hp' he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period
end
