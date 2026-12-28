module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Invariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Affine

/-! The protected modes are read on a single shell. Only the symmetric
traceless part needs an estimate as the shell shrinks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace WardFlux

open Critical.Interaction QFTInfra.CFT
local notation "axisSlot" => StressTensor.IsingIII.WardCharge.direction

variable {n k : ℕ} {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {y : Config 2 n}

/-- One isolating radius, allowed to depend on the magnetic configuration. -/
def Calibration (G : ScalarStressKernel 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ) : Prop :=
  ∀ n (l : Fin n → Fin 2) (y : Config 2 n), Function.Injective y →
    ∃ j : ℕ, Apart j y ∧ ∀ i : Fin n,
      (∀ b : Fin 3, translation G l i b j y = fderiv ℝ (K n l) y (axisSlot i b)) ∧
      dilation G l i j y = Δ * K n l y ∧
      ∀ a b : Fin 3, rotation G l i a b j y = 0

/-- Symmetric traceless part of the first spatial moment. -/
def shear (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2)
    (i : Fin n) (a b : Fin 3) (k : ℕ) (y : Config 2 n) : ℝ :=
  (affine G l i a b k y + affine G l i b a k y) / 2 -
    if a = b then dilation G l i k y / 3 else 0

def ShearLimit (G : ScalarStressKernel 2 (Fin 2)) : Prop :=
  ∀ n (l : Fin n → Fin 2) (i : Fin n) (a b : Fin 3), ShellLimit (shear G l i a b) 0

theorem Calibration.at_scale (hc : Calibration G K Δ) (hg : G.IsConformal (fun _ => Δ))
    (l : Fin n → Fin 2) (h : Apart k y) (i : Fin n) :
    (∀ b : Fin 3, translation G l i b k y = fderiv ℝ (K n l) y (axisSlot i b)) ∧
    dilation G l i k y = Δ * K n l y ∧
    ∀ a b : Fin 3, rotation G l i a b k y = 0 := by
  obtain ⟨j, hj, hq⟩ := hc n l y h.injective
  obtain ⟨hs, hd, hr⟩ := hq i
  rcases le_total j k with hjk | hkj
  · exact ⟨fun b => (translation_eq hg hj hjk l i b).symm.trans (hs b),
      (dilation_eq hg hj hjk l i).symm.trans hd,
      fun a b => (rotation_eq hg hj hjk l i a b).symm.trans (hr a b)⟩
  exact ⟨fun b => (translation_eq hg h hkj l i b).trans (hs b),
    (dilation_eq hg h hkj l i).trans hd,
    fun a b => (rotation_eq hg h hkj l i a b).trans (hr a b)⟩

theorem ShellLimit.of_equal {F : ℕ → Config 2 n → ℝ} {f : Config 2 n → ℝ}
    (he : ∀ k y, Apart k y → F k y = f y)
    (hc : ∀ y, Function.Injective y → ContinuousAt f y) : ShellLimit F f := by
  refine of_uniform ?_ hc
  intro L hL hd
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [apart_eventually hL hd] with k hk y hy
  rwa [he k y (hk y hy), dist_self]

theorem Calibration.affine_limit (hc : Calibration G K Δ) (hs : ShearLimit G)
    (hg : G.IsConformal (fun _ => Δ)) (hk : MagneticSmooth K) : AffineLimit G K Δ := by
  constructor
  · intro m l i b
    exact ShellLimit.of_equal (fun _ _ h => (hc.at_scale hg l h i).1 b)
      fun y hy => ((hk m l y hy).continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  intro m l i a b
  let f := fun y : Config 2 m => if a = b then Δ/3 * K m l y else 0
  have hf : ShellLimit (fun _ => f) f := by
    refine ShellLimit.of_equal (fun _ _ _ => rfl) fun y hy => ?_
    unfold f
    split
    · exact continuousAt_const.mul (hk m l y hy).continuousAt
    exact continuousAt_const
  refine ((hs m l i a b).add hf).congr ?_ (fun _ _ => zero_add _)
  intro j y hj
  obtain ⟨_, hd, hr⟩ := hc.at_scale hg l hj i
  have hsym := sub_eq_zero.mp (hr a b)
  dsimp only [shear, f]
  rw [hsym, hd]
  split <;> ring

private theorem fixed_of_limit {F : ℕ → ℝ} {d : ℝ} (ht : Tendsto F atTop (𝓝 d))
    (he : ∀ j, k ≤ j → F k = F j) : F k = d := by
  have ht' : Tendsto F atTop (𝓝 (F k)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop k).mono fun j hj => he j hj)
  exact tendsto_nhds_unique ht' ht

theorem AffineLimit.calibration (ha : AffineLimit G K Δ) (hg : G.IsConformal (fun _ => Δ)) :
    Calibration G K Δ := by
  intro m l y hy
  obtain ⟨k, hk⟩ := (apart_at hy).exists
  refine ⟨k, hk, fun i => ⟨fun b => ?_, ?_, fun a b => ?_⟩⟩
  · exact fixed_of_limit ((ha.shift m l i b).point y hy)
      (fun _ hj => translation_eq hg hk hj l i b)
  · apply fixed_of_limit (k := k) (F := fun j => dilation G l i j y) _
      (fun _ hj => dilation_eq hg hk hj l i)
    have h := (ShellLimit.sum fun a => ha.first m l i a a).point y hy
    simpa [dilation, Fin.sum_univ_three, show 3 * (Δ / 3 * K m l y) = Δ * K m l y by ring] using h
  · apply fixed_of_limit (k := k) (F := fun j => rotation G l i a b j y) _
      (fun _ hj => rotation_eq hg hk hj l i a b)
    have h := ((ha.first m l i a b).point y hy).sub ((ha.first m l i b a).point y hy)
    simpa only [rotation, eq_comm (a := b) (b := a), sub_self] using h

theorem AffineLimit.shear_limit (ha : AffineLimit G K Δ)
    (hg : G.IsConformal (fun _ => Δ)) (hk : MagneticSmooth K) : ShearLimit G := by
  intro m l i a b
  let f := fun y : Config 2 m => if a = b then Δ/3 * K m l y else 0
  have hf : ShellLimit (fun _ y => -f y) (fun y => -f y) := by
    refine ShellLimit.of_equal (fun _ _ _ => rfl) fun y hy => ?_
    apply ContinuousAt.neg
    unfold f
    split
    · exact continuousAt_const.mul (hk m l y hy).continuousAt
    exact continuousAt_const
  refine ((ha.first m l i a b).add hf).congr ?_ (fun _ _ => add_neg_cancel _)
  intro j y hj
  obtain ⟨_, hd, hr⟩ := (ha.calibration hg).at_scale hg l hj i
  have hsym := sub_eq_zero.mp (hr a b)
  dsimp only [shear, f]
  rw [hsym, hd]
  split <;> ring

theorem affineLimit_iff (hg : G.IsConformal (fun _ => Δ)) (hk : MagneticSmooth K) :
    AffineLimit G K Δ ↔ Calibration G K Δ ∧ ShearLimit G :=
  ⟨fun ha => ⟨ha.calibration hg, ha.shear_limit hg hk⟩,
    fun h => h.1.affine_limit h.2 hg hk⟩

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
