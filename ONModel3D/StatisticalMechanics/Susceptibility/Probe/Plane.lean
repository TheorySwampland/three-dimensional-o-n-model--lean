module

public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Basic
import ONModel3D.StatisticalMechanics.BondTransform

/-! A field varying in the first two coordinates, with the third coordinate
available for transverse comparison along the interpolation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe.Plane

open MeasureTheory LeeYang
open ExternalField.Decay (graphAction continuous_graphAction continuous_coord pair pair_nonneg
  covariance_le_pair covariance_axis)
open Stiffness.Slab (profile covariance_sum)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D)

def field (f g : V → ℝ) := A.w + profile A.i f + profile A.j g

def energy (f g : V → ℝ) := graphAction A.u A.v A.J (field A f g) 0

def read (f g : V → ℝ) (x : V) (a : Fin N) := mean (energy A f g) fun σ => (σ x).val a

def kernel (f g : V → ℝ) (x y : V) := pair A.k A.u A.v A.J (field A f g) 0 x y

omit [Fintype V] in
theorem field_i (f g : V → ℝ) (x : V) : field A f g x A.i = f x := by
  simp [field, profile, A.free_i, A.ij]

omit [Fintype V] in
theorem field_j (f g : V → ℝ) (x : V) : field A f g x A.j = g x := by
  simp [field, profile, A.free_j, A.ij.symm]

omit [Fintype V] in
theorem field_k (f g : V → ℝ) (x : V) : field A f g x A.k = 0 := by
  simp [field, profile, A.free_k, A.ik.symm, A.jk.symm]

theorem continuous_energy (f g : V → ℝ) : Continuous (energy A f g) :=
  continuous_graphAction _ _ _ _ _

theorem energy_zero (f : V → ℝ) : energy A f 0 = A.action f := by
  rw [energy, field, show profile A.j (0 : V → ℝ) = 0 from by funext x k; simp [profile], add_zero]
  rfl

theorem read_zero (f : V → ℝ) (x : V) : read A f 0 x A.i = A.m f x := by
  rw [read, energy_zero]; rfl

theorem nonneg (f g : V → ℝ) (x y : V) : 0 ≤ kernel A f g x y :=
  pair_nonneg A.ferro (field_k A f g) (fun _ => rfl) x y

theorem diag_pos (f g : V → ℝ) (x : V) : 0 < kernel A f g x x := by
  have hc : Continuous fun σ : V → Spin N =>
      (σ x).val A.k * (σ x).val A.k * Real.exp (energy A f g σ) :=
    ((continuous_coord x A.k).mul (continuous_coord x A.k)).mul (continuous_energy A f g).rexp
  have hp : ∀ σ : V → Spin N, 0 ≤ (σ x).val A.k * (σ x).val A.k * Real.exp (energy A f g σ) :=
    fun _ => mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le
  refine div_pos (lt_of_le_of_ne (integral_nonneg hp) ?_) (LeeYang.partition_pos (continuous_energy A f g))
  intro he
  have ha := (integral_eq_zero_iff_of_nonneg hp
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).mp he.symm
  have : (prior V N).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure fun _ : V => sphereLaw N
  have h := (Continuous.ae_eq_iff_eq (prior V N) hc continuous_const).mp ha
  let s : Spin N := ⟨EuclideanSpace.single A.k 1, by simp⟩
  have hs : s.val A.k = 1 := by simp [s]
  have h1 := congrFun h (fun _ => s)
  simp only [hs, one_mul] at h1
  exact (Real.exp_pos _).ne' h1

theorem cov (f g : V → ℝ) (x y : V) :
    covariance (energy A f g) (fun σ => (σ x).val A.k) (fun σ => (σ y).val A.k) =
      kernel A f g x y :=
  covariance_axis (field_k A f g) (fun _ => rfl) x y

theorem kernel_zero (f : V → ℝ) (x y : V) : kernel A f 0 x y = A.T f x y := by
  have hk : ∀ z, (A.w + profile A.i f) z A.k = 0 := by
    intro z
    simp [profile, A.ik.symm, A.free_k]
  rw [← cov, energy_zero]
  refine le_antisymm ((le_abs_self _).trans (covariance_le_pair A.ferro (free A f)
    (fun _ _ => le_rfl) (fun _ => rfl) A.jk A.jk x y)) ?_
  have h := covariance_le_pair (u := A.u) (v := A.v) A.ferro hk (A := 0)
    (fun _ _ => le_rfl) (fun _ => rfl) A.jk.symm A.jk.symm x y
  rw [covariance_axis (free A f) (fun _ => rfl)] at h
  rw [Frame.action, covariance_axis hk (fun _ => rfl)]
  exact (le_abs_self _).trans h

theorem ward {a : Fin N} (ha : a ≠ A.k) (f g : V → ℝ) (x : V) :
    read A f g x a = ∑ y, field A f g y a * kernel A f g x y := by
  have hd := ExternalField.Decay.ward (f := fun _ => 1) (u := A.u) (v := A.v) (J := A.J)
    ha.symm (field_k A f g) (A := 0) (fun _ => rfl) x
  have hc (σ : V → Spin N) :
      LayerBridge.Capacity.current A.u A.v A.J A.k a (fun _ => 1) σ = 0 := by
    simp [LayerBridge.Capacity.current]
  simp only [hc, neg_zero, zero_add, one_mul] at hd
  rw [read, energy, hd, ExternalField.Decay.mean_torque]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [kernel, Pi.zero_apply, zero_mul, sub_zero, one_mul, pair, mul_comm]

theorem ward_i (f g : V → ℝ) (x : V) :
    read A f g x A.i = ∑ y, f y * kernel A f g x y := by
  simp only [ward A A.ik, field_i]

theorem ward_j (f g : V → ℝ) (x : V) :
    read A f g x A.j = ∑ y, g y * kernel A f g x y := by
  simp only [ward A A.jk, field_j]

theorem read_j_pos (f : V → ℝ) {g : V → ℝ} (hg : ∀ x, 0 < g x) (x : V) :
    0 < read A f g x A.j := by
  rw [ward_j]
  exact Finset.sum_pos' (fun y _ => mul_nonneg (hg y).le (nonneg A f g x y))
    ⟨x, Finset.mem_univ _, mul_pos (hg x) (diag_pos A f g x)⟩

theorem projected (f g : V → ℝ) (x : V) :
    covariance (energy A f g) (fun σ => (σ x).val A.k) (projection g A.k) =
      read A f g x A.j := by
  rw [covariance_sum (continuous_energy A f g) (continuous_coord x A.k), ward_j]
  simp only [cov]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe.Plane
end
