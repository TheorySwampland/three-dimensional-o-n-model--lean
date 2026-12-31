module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Adjustment

/-! Choose a fixed tolerance before taking any layer or terminal
position. The same correction gives the rows at all depths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration

open Filter Finset Reference Carrier
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Precision.Activity (size)
open scoped Classical Topology

variable {A E : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m r M : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {hc : Meet.Mixing.Interior K} {δ D : ℝ}

namespace Adjustment

variable (R : Adjustment A E m r) (p : Law A)

def Safe (R : Adjustment A E m r) (hc : Meet.Mixing.Interior K) (δ : ℝ) :=
  ∀ w a, R.fee * δ ≤ (rule hc 0 w).mass a / 2

theorem tolerance [Nonempty A] (hc : Meet.Mixing.Interior K) :
    ∃ δ > (0:ℝ), R.Safe hc δ := by
  obtain ⟨κ,hκ,h⟩ := K.positive
  have hf := R.fee_nonneg
  refine ⟨κ/2/(R.fee+1),by positivity,fun w a => ?_⟩
  refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (by positivity : 0 ≤ κ/2/(R.fee+1))).trans ?_
  rw [mul_div_cancel₀ _ (by positivity : R.fee+1 ≠ 0)]
  exact div_le_div_of_nonneg_right (h _ a) (by norm_num)

variable {R p} (hs : R.Safe hc δ) (hd : 0 ≤ D) (ht : D ≤ δ)

include hs hd ht in
theorem small (d : Children A E m) (h : ∀ x, size (d x) ≤ D) (w : Word A m) (a : A) :
    |R.change p d w a| ≤ (rule hc 0 w).mass a / 2 :=
  (R.bound p d hd h w a).trans ((mul_le_mul_of_nonneg_left ht R.fee_nonneg).trans (hs w a))

variable (ho : Tier.Respects β K) (hk : Spin.Central m r (rule hc))
    (d : ℕ → Children A E m)
    (he : ∀ i, Equivariant β (R.change p (d i)))
    (hb : ∀ i x, size (d i x) ≤ D * (((width m:ℝ)^M)⁻¹)^i)

def correct :
    Plan β hc r M (R.fee * D) where
  change i := R.change p (d i)
  old := ho
  support := hk
  inner i := R.change_inner p _
  symmetric := he
  centered i := R.change_zero p _
  small i := small hs hd ht (d i) (fun x => by
    have hw : 1 ≤ (width m:ℝ) := by exact_mod_cast (show 1 ≤ width m by unfold width; omega)
    exact (hb i x).trans (mul_le_of_le_one_right hd
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hw)))))
  bound i w a := (R.bound p _ (by positivity) (hb i) w a).trans_eq (mul_assoc ..).symm

theorem calibrated [Nonempty A] {ι : Type*} {l : Filter ι}
    (d' : ι → ℕ → Site → Children A E m) (rules : ι → ℕ → Site → Word A m → Law A)
    (hr : ∀ i z w a, ∀ᶠ j in l,
      (rules j i z w).mass a = (rule hc 0 w).mass a + R.change p (d' j i z) w a)
    (hl : ∀ i z x (L : (A → E) →L[ℝ] ℝ),
      Tendsto (fun j => L (d' j i z x)) l (𝓝 (L (d i x)))) (i : ℕ) (z : Site)
    (w : Word A m) (a : A) :
    Tendsto (fun j => (rules j i z w).mass a) l
      (𝓝 ((rule ((correct hs hd ht ho hk d he hb).build.interior i) 0 w).mass a)) := by
  rw [Plan.mass]
  exact (tendsto_const_nhds.add
    (R.limit p (d i) (fun j => d' j i z) (hl i z) w a)).congr' ((hr i z w a).mono fun _ h => h.symm)

end Adjustment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration
end
