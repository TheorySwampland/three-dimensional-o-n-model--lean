module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Local.Shift

/-! A large inner response selects a primary maximum with uniform estimates in its whole neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum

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
open scoped Topology

variable {β C B N D δ ε : ℝ} {μ : Collision.State} {a b x y z : Site}
    {R r T n J k : ℕ} {l : Observable → ℝ}

def localStrength (β : ℝ) (μ : Collision.State) (a b z : Site) :=
  strength β (outer μ (dipole (a-z) (b-z)))

structure Available (β : ℝ) (μ : Collision.State) (a b : Site) (n T : ℕ) (C : ℝ) : Prop where
  row : Row β μ
  pos : 0 < readCharge μ (dipole a b)
  reader : ∀ z ∈ box T, Reader β T (outer μ (dipole (a-z) (b-z)))
  price : ∀ z ∈ box T, ∀ R : ℕ, n ≤ R → R ≤ T →
    Strong β 128 (outer μ (dipole (a-z) (b-z))) R C

structure Peak (β : ℝ) (μ : Collision.State) (a b : Site) (n J R : ℕ) (N : ℝ) : Prop where
  row : Row β μ
  pos : 0 < readCharge μ (dipole a b)
  low : n ≤ R
  positive : 0 < N
  reader : Reader β (J*R) (outer μ (dipole a b))
  sharp : ¬Strong β 128 (outer μ (dipole a b)) R (N/2)
  price : ∀ x ∈ box (J*R), ∀ s : ℕ, n ≤ s → s ≤ J*R →
    Strong β 128 (outer μ (dipole (a-x) (b-x))) s
      (N * (2 * ((s:ℝ)/R))^(95/32:ℝ))

theorem select (hn : 0 < n) (hk : 0 < k) (hC : 0 < C)
    (ha : Available β μ a b n T C) (hl : n ≤ r) (hu : r ≤ T) (hr : r ≤ k*n)
    (hd : D ≤ strength β (outer μ (dipole a b)) r)
    (hs : (2*(J:ℝ))^(95/32:ℝ) * C < ((T:ℝ)/r)^(95/32:ℝ) * D) :
    ∃ z ∈ box T, ∃ R N, R ≤ T ∧ D / (k:ℝ)^(95/32:ℝ) ≤ N ∧
      Peak β μ (a-z) (b-z) n J R N ∧ ∀ x ∈ box (J*R), z+x ∈ box T := by
  let F := localStrength β μ a b
  obtain ⟨z,R,h⟩ := best F (hl.trans hu)
  have h₀ : D ≤ F 0 r := by simpa only [F,localStrength,sub_zero] using hd
  have hs' := hs.trans_le ((mul_le_mul_of_nonneg_left h₀
    (Real.rpow_nonneg (by positivity) (95/32:ℝ))).trans (h.origin hl hu))
  have hR := hn.trans_le h.low
  have hs₀ : 0 < score F T z R := lt_of_le_of_lt (by positivity) hs'
  have hN : 0 < F z R := pos_of_mul_pos_right hs₀
    (Real.rpow_nonneg (div_nonneg h.nonneg (Nat.cast_nonneg R)) _)
  have hm := h.room hR hC.le (strength_le hC.le (ha.price z h.center R h.low h.high)) hs'
  have hlow := (div_le_div_of_nonneg_right h₀ (by positivity : 0 ≤ (k:ℝ)^(95/32:ℝ))).trans
    (h.lower hn hN.le hk hl hu hr)
  refine ⟨z,h.center,R,F z R,h.high,hlow,⟨ha.row,?_,h.low,hN,
    (ha.reader z h.center).resize (Best.inside hm),strength_sharp hN,?_⟩,
    fun _ hx => (Best.nearby hm hx).1⟩
  · rw [Truncate.IR.read_shift ha.row]
    exact ha.pos
  intro x hx s h₁ h₂
  have he (u : Site) : u-z-x = u-(z+x) := by abel
  rw [he,he]
  have ht := ha.price _ (Best.nearby hm hx).1 s h₁ (h₂.trans (Best.inside hm))
  exact (strength_attained hC.le ht).2.weaken (h.slope hm hn hN.le hx h₁ h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum
end
