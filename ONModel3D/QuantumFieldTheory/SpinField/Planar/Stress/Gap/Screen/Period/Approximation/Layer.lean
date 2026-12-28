module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Approximation.Periodic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Grid.Location
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Near.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Lattice

/-! # Exact expansion of the two-bond test into time layers -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology
open StatisticalMechanics Construction

namespace Approximation.Layer

open StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

variable {R L s : ℕ} {C : ℝ} {a : Site → ℝ}

def times (R : ℕ) := Finset.Icc (-(4*(R:ℤ))) (4*(R:ℤ))

def slice (L : ℕ) (a : Site → ℝ) (t : ℤ) (z : Grid.B L) : ℝ := a (Near.lift z t)

def row (L : ℕ) (a : Site → ℝ) (t : ℤ) := V betaChi (t:Time L) (slice L a t)

theorem card_times (hR : 0 < R) : ((times R).card:ℝ) ≤ 9 * (R:ℝ) := by
  have hc : (times R).card ≤ 9*R := by rw [times, Int.card_Icc]; omega
  exact_mod_cast hc

theorem slice_bound (ha : Smooth R C a) (t : ℤ) (z : Grid.B L) :
    |slice L a t z| ≤ C := ha.bound _

theorem slice_zero (ha : Smooth R C a) (t : ℤ) (z : Grid.B L)
    (hz : z.val ∉ box (4*R)) : slice L a t z = 0 := by
  refine ha.support _ fun hx => hz ?_
  refine (box_mem_iff _ _).mpr fun i => ?_
  by_cases hi : i = 0
  · rw [hi, Grid.flat]
    omega
  simpa only [Near.lift, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero] using
    (box_mem_iff _ _).mp hx i

theorem row_zero {u : Site} (h : ∀ x, x-u ∉ box s → a x = 0)
    {t : ℤ} (ht : ¬ (-(s:ℤ) ≤ t-u 0 ∧ t-u 0 ≤ s)) (σ : SpinTable L (Grid.B L)) :
    row L a t σ = 0 := by
  refine Finset.sum_eq_zero fun z _ => ?_
  have hz : Near.lift z t - u ∉ box s := by
    intro hx
    apply ht
    simpa only [Pi.sub_apply, Near.time_lift] using (box_mem_iff _ _).mp hx 0
  rw [slice, h _ hz, zero_mul]

theorem continuous_row (L : ℕ) (a : Site → ℝ) (t : ℤ) : Continuous (row L a t) :=
  continuous_finsetSum _ fun z _ => continuous_const.mul (Sign.continuous_D _ _ z)

theorem expansion (hR : 0 < R) (hL : 16*R ≤ L) (ha : Smooth R C a) (F : Site → ℝ) :
    (∑ x ∈ box (4*R), a x * F x) =
      ∑ t ∈ times R, ∑ z : Grid.B L, slice L a t z * F (Near.lift z t) := by
  let p (q : ℤ × Grid.B L) := Near.lift q.2 q.1
  have hi : Function.Injective p := by
    rintro ⟨t,z⟩ ⟨t',z'⟩ he
    change Near.lift z t = Near.lift z' t' at he
    have ht := congrFun he 0
    rw [Near.time_lift,Near.time_lift] at ht
    subst t'
    exact Prod.ext rfl (Subtype.ext (add_right_cancel he))
  have hb : box (4*R) ⊆ ((times R) ×ˢ Finset.univ).image p := by
    intro x hx
    have hh := Grid.dropTime_mem (L := L)
      (Critical.Cut.box_subset (by omega : 4*R ≤ 4*(L-1)) hx)
    have ht : x 0 ∈ times R := by
      have := (box_mem_iff _ _).mp hx 0
      rw [times, Finset.mem_Icc]
      omega
    refine Finset.mem_image.mpr ⟨(x 0, ⟨Grid.dropTime x,hh⟩),
      Finset.mem_product.mpr ⟨ht, Finset.mem_univ _⟩, ?_⟩
    exact sub_add_cancel _ _
  rw [Finset.sum_subset hb (fun x _ hx => by rw [ha.support x hx,zero_mul]),
    Finset.sum_image hi.injOn, Finset.sum_product]
  rfl

theorem read_bond {I : Type} (φ : Site → I) (x : Site) (σ : I → Circle) :
    Current.bond betaChi 0 x (fun y => XY.point.symm (σ (φ y))) = Local.lifted φ 0 x σ := by
  have he := Flow.bond_im (fun y => XY.point.symm (σ (φ y))) (x,0)
  simpa only [Flow.charge,target,XY.point.apply_symm_apply,mul_neg,← neg_mul,Local.lifted] using he

theorem read_block (hR : 0 < R) (hL : 16*R ≤ L) (ha : Smooth R C a)
    (σ : SpinTable L (Grid.B L)) :
    Local.read (Grid.site L) (Block R a) σ = (∑ t ∈ times R, row L a t σ) / R := by
  rw [Local.read,Block,expansion hR hL ha]
  refine congrArg (· / (R:ℝ)) (Finset.sum_congr rfl fun t _ => ?_)
  refine Finset.sum_congr rfl fun z _ => ?_
  have ht : Near.lift z t - Pi.single 0 1 = Near.lift z (t-1) := by
    rw [sub_eq_iff_eq_add,Near.lift_next,sub_add_cancel]
  rw [ht,read_bond,read_bond,Near.D_lift]
  rfl

variable [NeZero L] {b : Site → ℝ}

def entry (L : ℕ) [NeZero L] (a b : Site → ℝ) (t t' : ℤ) : ℝ :=
  Twist.average (Near.test L) (fun σ => row L a t σ * row L b t' σ)

theorem average (hR : 0 < R) (hL : 16*R ≤ L) (ha : Smooth R C a) (hb : Smooth R C b) :
    Twist.average (weight L (Grid.u L) (Grid.v L) betaChi)
      (Local.read (Grid.site L) (fun σ => Block R a σ * Block R b σ)) =
      (∑ t ∈ times R, ∑ t' ∈ times R, entry L a b t t') / (R:ℝ)^2 := by
  let F (t t' : ℤ) (σ : SpinTable L (Grid.B L)) :=
    row L a t σ * row L b t' σ * Near.test L σ
  have hi (t t' : ℤ) : Integrable (F t t') (XY.product _) := by
    have hw : Continuous (Near.test L) := Twist.continuous_graphWeight _ _ _
    have hf := ((continuous_row L a t).mul (continuous_row L b t')).mul hw
    exact hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (σ : SpinTable L (Grid.B L)) :
      Local.read (Grid.site L) (fun σ => Block R a σ * Block R b σ) σ *
        weight L (Grid.u L) (Grid.v L) betaChi σ =
        (∑ t ∈ times R, ∑ t' ∈ times R, F t t' σ) / (R:ℝ)^2 := by
    change Local.read (Grid.site L) (Block R a) σ * Local.read (Grid.site L) (Block R b) σ *
      Near.test L σ = _
    rw [read_block hR hL ha, read_block hR hL hb, div_mul_div_comm, ← sq,
      div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_mul]
    refine congrArg (· / (R:ℝ)^2) (Finset.sum_congr rfl fun t _ => ?_)
    rw [Finset.mul_sum,Finset.sum_mul]
  rw [Twist.average]
  simp only [he]
  rw [integral_div, div_right_comm, integral_finsetSum _
    (fun t _ => integrable_finsetSum _ fun t' _ => hi t t'), Finset.sum_div]
  refine congrArg (· / (R:ℝ)^2) (Finset.sum_congr rfl fun t _ => ?_)
  rw [integral_finsetSum _ (fun t' _ => hi t t'), Finset.sum_div]
  rfl

end Approximation.Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period
end
