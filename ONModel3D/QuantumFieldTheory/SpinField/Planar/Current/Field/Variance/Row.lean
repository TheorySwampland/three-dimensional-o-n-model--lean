module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Sine.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair

@[expose] public section

/-! Pass the periodic meeting terms to the lattice after fixing the
radius and the positive field. The exterior sum is dominated by the
same transverse kernel as the physical sine row. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Variance

open Filter NonGaussian Threshold Qualification StatisticalMechanics
open IntegerCharge.Growth.History (State)
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter.Large.Response (gap level)
open Stiffness.Slab (torusKernel)
open Susceptibility
open scoped Classical Topology

def U (L : Side) (h : ℝ) := gap (N := 2) betaChi (project L) 0 1 h

def m (L : Side) (h : ℝ) := level (N := 2) betaChi (project L) 0 h

def near (L : Side) (s : ℕ) := (box s).image (project L)

def outside (L : Side) (s : ℕ) (h : ℝ) (z : Cube L) :=
  if z ∈ near L s then 0 else
    periodicSine L h z * (periodicSine L h z + 2 * U L h / m L h * periodicMixed L h z)

variable {h : ℝ} {L : Side}

theorem tendsto_U (hh : 0 < h) : Tendsto (fun L => U L h) atTop (𝓝 (harmonic h)) :=
  harmonic_limit hh

theorem tendsto_m (hh : 0 < h) : Tendsto (fun L => m L h) atTop (𝓝 (magnet h)) :=
  Kernel.tendsto_magnetization (N := 2) (i := 0) (by decide) betaChi_pos hh 0

theorem near_fixed (s : ℕ) (x : Site) :
    ∀ᶠ L : Side in atTop, project L x ∈ near L s ↔ x ∈ box s := by
  filter_upwards [Kernel.eventually_injOn (insert x (box s))] with L hL
  constructor
  · intro hx
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hx
    have ht : y = x := hL (Finset.mem_insert_of_mem hy) (Finset.mem_insert_self ..) he
    exact ht ▸ hy
  exact fun hx => Finset.mem_image_of_mem _ hx

theorem outside_limit (hh : 0 < h) (s : ℕ) (x : Site) :
    Tendsto (fun L : Side => outside L s h (project L x)) atTop (𝓝 (exterior s h x)) := by
  by_cases hx : x ∈ box s
  · rw [exterior,ite_eq_left hx]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [near_fixed s x] with L hL
    exact (ite_eq_left (hL.mpr hx)).symm
  rw [exterior,ite_eq_right hx]
  have ht := ((tendsto_U hh).const_mul 2).div (tendsto_m hh) (magnet_pos hh).ne'
  refine ((sine_limit hh x).mul
    ((sine_limit hh x).add (ht.mul (mixed_limit hh x)))).congr' ?_
  filter_upwards [near_fixed s x] with L hL
  exact (ite_eq_right (mt hL.mp hx)).symm

private theorem dominate {a b K d D : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ 4 * K) (hb' : b ≤ 2 * K) (hK : K ≤ 1) (hK' : K ≤ Real.sqrt K)
    (hd : 0 ≤ d) (hd' : d ≤ D) :
    |a * (a + d*b)| ≤ (4 * (4 + D*2)) * Real.sqrt K := by
  have h₁ : 0 ≤ a + d*b := add_nonneg ha (mul_nonneg hd hb)
  have h₂ : a + d*b ≤ 4 + D*2 := add_le_add (by linarith only [ha',hK])
    (mul_le_mul hd' (by linarith only [hb',hK]) hb (hd.trans hd'))
  rw [abs_of_nonneg (mul_nonneg ha h₁),mul_right_comm (4:ℝ)]
  exact mul_le_mul (ha'.trans (mul_le_mul_of_nonneg_left hK' (by norm_num))) h₂ h₁
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

theorem exterior_limit (hh : 0 < h) (s : ℕ) :
    Summable (exterior s h) ∧
    Tendsto (fun L : Side => ∑ z, outside L s h z) atTop (𝓝 (∑' x, exterior s h x)) := by
  let D := 2 * harmonic h / magnet h + 1
  have hD : 0 ≤ D := by
    have hu := harmonic_pos hh
    have hm := magnet_pos hh
    unfold D
    positivity
  have ht := ((tendsto_U hh).const_mul 2).div (tendsto_m hh) (magnet_pos hh).ne'
  refine Kernel.sum_limit (N := 2) (i := 0) (j := 1) (by decide) (by decide) betaChi_pos hh
    (F := fun L => outside L s h) (C := 4 * (4 + D*2)) (d := 0) (outside_limit hh s) ?_
  filter_upwards [ht.eventually (Iio_mem_nhds (show 2 * harmonic h / magnet h < D by
    unfold D; linarith only)),(tendsto_U hh).eventually (Ioi_mem_nhds (harmonic_pos hh)),
    (tendsto_m hh).eventually (Ioi_mem_nhds (magnet_pos hh))] with L hL hu hm z
  rw [outside,pow_zero,mul_one]
  split
  · rw [abs_zero]
    positivity
  exact dominate (periodic_sine_nonneg hh.le _)
    ((periodic_nonneg hh.le _).trans (periodic_le_mixed hh.le _))
    (periodic_sine_le h z) (periodic_mixed_le h z)
    (Kernel.torus_le_one ..) (Kernel.torus_le_sqrt (by decide) betaChi_pos.le h z)
    (by positivity) hL.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Variance
end

/-! The diagonal, near and far costs have separate multiplicative
constants. Their limits are taken before comparing with the common
lattice cost. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Variance

open Filter NonGaussian Threshold Qualification StatisticalMechanics
open IntegerCharge.Growth.History (State)
open PhaseDiagram.Threshold (Side Cube project)
open PhaseDiagram.Pressure (box_mem_iff)
open scoped Classical Topology

variable {ν : State} {h : ℝ} {L : Side} {s : ℕ}

theorem near_neg {z : Cube L} (hz : z ∈ near L s) : -z ∈ near L s := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  refine Finset.mem_image.mpr ⟨-x,?_,map_neg _ _⟩
  rw [box_mem_iff] at hx ⊢
  intro i
  rw [Pi.neg_apply]
  specialize hx i
  omega

theorem zero_near (L : Side) (s : ℕ) : 0 ∈ near L s := by
  refine Finset.mem_image.mpr ⟨0,?_,map_zero _⟩
  rw [box_mem_iff]
  intro i
  simp

def budget (L : Side) (s : ℕ) (h : ℝ) :=
  4 * U L h ^ 2 + 6 * U L h ^ 2 * (∑ x ∈ box s, periodicSine L h (project L x))
    + 4 * ∑ z, outside L s h z

def lattice (s : ℕ) (h : ℝ) :=
  4 * harmonic h ^ 2 + 6 * harmonic h ^ 2 * (∑ x ∈ box s, sine h x)
    + 4 * ∑' x, exterior s h x

theorem budget_limit (hh : 0 < h) (s : ℕ) :
    Tendsto (fun L : Side => budget L s h) atTop (𝓝 (lattice s h)) := by
  have hu := (tendsto_U hh).pow 2
  have hi := tendsto_finsetSum (box s) (fun x _ => sine_limit hh x)
  exact ((hu.const_mul 4).add ((hu.const_mul 6).mul hi)).add
    ((exterior_limit hh s).2.const_mul 4)

def envelope (ν : State) (C : ℝ) (L : Side) (s : ℕ) (h : ℝ) :=
  64 * (h * m L h) * (2 * (C * ((s:ℝ)^3 * amplitude ν s ^ 4)) + budget L s h)

theorem limit_bound (ν : State) (s : ℕ) {C : ℝ} (hc : 0 ≤ C) (hh : 0 < h) :
    64 * (h * magnet h) * (2 * (C * ((s:ℝ)^3 * amplitude ν s ^ 4)) + lattice s h) ≤
      64 * (2*C + 6) * (h * magnet h * meeting ν s h) := by
  have hm := magnet_pos hh
  have hi : 0 ≤ ∑ x ∈ box s, sine h x :=
    Finset.sum_nonneg fun _ _ => (sine_bounds hh _).1
  have he : 0 ≤ ∑' x, exterior s h x := tsum_nonneg (exterior_nonneg hh s)
  rw [show 64 * (2*C + 6) * (h * magnet h * meeting ν s h) =
    64 * (h * magnet h) * ((2*C+6) * meeting ν s h) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold lattice meeting interior
  have ht : 0 ≤ (s:ℝ)^3 * amplitude ν s ^ 4 := by positivity
  linarith only [ht,he,sq_nonneg (harmonic h),mul_nonneg hc he,
    mul_nonneg hc (sq_nonneg (harmonic h)),mul_nonneg hc (mul_nonneg (sq_nonneg (harmonic h)) hi)]

theorem eventual_bound (ν : State) (s : ℕ) {C : ℝ} (hc : 0 ≤ C)
    (hh : 0 < h) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : Side in atTop, envelope ν C L s h ≤
      64 * (2*C + 6) * (h * magnet h * meeting ν s h) + ε := by
  have ht := (((tendsto_m hh).const_mul h).const_mul 64).mul
    ((budget_limit hh s).const_add (2 * (C * ((s:ℝ)^3 * amplitude ν s ^ 4))))
  exact (ht.eventually (Iio_mem_nhds
    ((limit_bound ν s hc hh).trans_lt (lt_add_of_pos_right _ he)))).mono (fun _ hL => le_of_lt hL)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Variance
end

/-! Sum the diagonal, local and remote pair costs over a periodic
cube. Keep the two orders of the mixed correlation separate until
the sum over displacements. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Variance

open NonGaussian Threshold Qualification StatisticalMechanics
open IntegerCharge.Growth.History (State)
open PhaseDiagram.Threshold (Side Cube project)
open scoped Classical

variable {ν : State} {h : ℝ} {L : Side} {s : ℕ}

private def localPart (L : Side) (s : ℕ) (h : ℝ)
    (F : Cube L → Cube L → ℝ) (x z : Cube L) :=
  if z ∈ near L s then 2 * F x (x+z) + 6 * U L h ^ 2 * periodicSine L h z else 0

private theorem combine (F W : Cube L → Cube L → ℝ)
    (hi : ∀ x y, W x y ≤ 2 * F x y + 6 * U L h ^ 2 * periodicSine L h (y-x) +
      4 * U L h ^ 2 * if x = y then 1 else 0)
    (ho : ∀ x y, x ≠ y → W x y ≤ 2 * periodicSine L h (y-x) ^ 2 +
      4 * U L h * periodicMixed L h (y-x) * periodicSine L h (y-x) / m L h +
      4 * U L h * periodicMixed L h (x-y) * periodicSine L h (x-y) / m L h)
    (x z : Cube L) :
    W x (x+z) ≤ localPart L s h F x z +
      (if z = 0 then 4 * U L h ^ 2 else 0) +
      2 * outside L s h z + 2 * outside L s h (-z) := by
  have h₁ : x + z - x = z := by abel
  have h₂ : x - (x+z) = -z := by abel
  have he : x = x + z ↔ z = 0 := by
    constructor
    · intro hx
      rw [← hx,sub_self] at h₁
      exact h₁.symm
    intro hz
    rw [hz,add_zero]
  by_cases hz : z ∈ near L s
  · have ht := hi x (x+z)
    simp only [localPart,outside,h₁,he,hz,near_neg hz,ite_true,mul_zero,add_zero,mul_ite,
      mul_one] at ht ⊢
    exact ht
  have hn : -z ∉ near L s := fun h => hz (neg_neg z ▸ near_neg h)
  have hu : z ≠ 0 := fun e => hz (e.symm ▸ zero_near L s)
  have ht := ho x (x+z) (mt he.mp hu)
  rw [h₁,h₂] at ht
  rw [localPart,ite_eq_right hz,ite_eq_right hu,outside,outside,ite_eq_right hz,ite_eq_right hn]
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht,sq_nonneg (periodicSine L h (-z))]

private theorem local_sum (F : Cube L → Cube L → ℝ)
    (hp : Set.InjOn (project L) (box s : Set Site)) (x : Cube L) :
    (∑ z, localPart L s h F x z) =
      2 * (∑ u ∈ box s, F x (x + project L u)) +
      6 * U L h ^ 2 * ∑ u ∈ box s, periodicSine L h (project L u) := by
  unfold localPart
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,near,
    Finset.sum_image hp,Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]

variable (F W : Cube L → Cube L → ℝ)
  (hi : ∀ x y, W x y ≤ 2 * F x y + 6 * U L h ^ 2 * periodicSine L h (y-x) +
    4 * U L h ^ 2 * if x = y then 1 else 0)
  (ho : ∀ x y, x ≠ y → W x y ≤ 2 * periodicSine L h (y-x) ^ 2 +
    4 * U L h * periodicMixed L h (y-x) * periodicSine L h (y-x) / m L h +
    4 * U L h * periodicMixed L h (x-y) * periodicSine L h (x-y) / m L h)
  (hp : Set.InjOn (project L) (box s : Set Site))

include hi ho hp in
theorem row (x : Cube L) :
    (∑ y, W x y) ≤ 2 * (∑ u ∈ box s, F x (x + project L u)) + budget L s h := by
  rw [← Equiv.sum_comp (Equiv.addLeft x) (W x)]
  refine (Finset.sum_le_sum fun z _ => combine (s := s) F W hi ho x z).trans_eq ?_
  simp only [Finset.sum_add_distrib,local_sum F hp,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,← Finset.mul_sum,budget]
  have he : (∑ z : Cube L, outside L s h (-z)) = ∑ z, outside L s h z :=
    Equiv.sum_comp (Equiv.neg _) (outside L s h)
  rw [he]
  ring

include hi ho hp in
theorem sum_bound :
    (∑ x, ∑ y, W x y) ≤ 2 * (∑ x, ∑ u ∈ box s, F x (x + project L u)) +
      Fintype.card (Cube L) * budget L s h := by
  refine (Finset.sum_le_sum fun x _ => row F W hi ho hp x).trans_eq ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem normalize {d a b v rate r B P : ℝ}
    (hv : 0 < v) (hl : 0 ≤ rate) (ha : 0 ≤ a)
    (hd : (v * d^2)^2 ≤ 32 * (2 * (v * rate)) * b + 2 * a * r)
    (hr : r ≤ 3 * (v * rate)) (hs : a + b ≤ 2 * P + v * B)
    {p : ℝ} (hp : P ≤ v * p) :
    d^4 ≤ 64 * rate * (2*p + B) := by
  have he : a+b ≤ v * (2*p+B) := by linarith only [hs,hp]
  have h₁ := mul_le_mul_of_nonneg_left hr ha
  have h₂ := mul_le_mul_of_nonneg_left he (mul_nonneg hv.le hl)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hv)
  linarith only [h₁,h₂,hd,mul_nonneg ha (mul_nonneg hv.le hl)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Variance
end
