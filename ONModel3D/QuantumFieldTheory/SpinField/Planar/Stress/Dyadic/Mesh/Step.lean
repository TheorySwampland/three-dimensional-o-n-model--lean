module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Transfer
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Tactic.Ring

/-!
# Changing the net on the same lattice

The support radius, free cube and mirror interval all vary with the
larger length. A single threshold for the first length controls every
intermediate mesh in the entire dyadic block.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh

open Critical Filter MeasureTheory Real
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Network}
    {h : ℕ → ℝ} {A C K q H p ε γ c F a δ : ℝ}

theorem MirrorBound.step (hm : MirrorBound ν U h A C ε γ c H p)
    (hl : LocalBound ν U h A C K q)
    (hh : ReportScaleBound h a δ)
    (ht : Tendsto (fun n : ℕ => n * h n) atTop atTop)
    (hadj : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → m ≤ 2 * n → Adjacent h n m)
    (hA : 0 ≤ A) (hC : 0 < C) (hK : 0 < K) (hq : 0 ≤ q)
    (hε : 0 < ε) (hγ : 1 < A * γ) (hc : 0 < c) (hH : 0 < H) (hp : 0 ≤ p)
    (hF : 0 < F) (htr : Shell.TransfersL2 ν (3 + ε) F) :
    ∃ G : ℝ, 0 < G ∧ ∀ᶠ n : ℕ in atTop,
      ∀ m : ℕ, n ≤ m → m ≤ 2 * n → ∀ P : Part,
        (m : ℝ) ^ 3 * prediction (probe U h A P m - probe U h A P n) m ≤
          G * h n ^ (ε / 2) := by
  obtain ⟨b, hb, hm⟩ := hm
  let k := b + 2
  let r := reportRadius h C A
  let R := (k : ℝ) * (2 * C)
  have hk : 0 < k := by unfold k; positivity
  have hR : 0 < R := by unfold R; positivity
  let G := F * (R ^ (3 + ε) * (18 * K) + 2 * H)
  have hG : 0 < G := by unfold G; positivity
  refine ⟨G, hG, ?_⟩
  have hrt : Tendsto (fun m => k * r m) atTop atTop := by
    exact tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left (r m) hk)
      (hh.tendsto_radius hC hA ht)
  have hfits : ∀ᶠ m : ℕ in atTop, 2 * (k * r m) ≤ m := by
    filter_upwards [hh.radius_fits hC hA ht (2 * k) zero_lt_one] with m hu
    simpa [mul_assoc, r] using hu
  have hupper : ∀ᶠ m : ℕ in atTop,
      ((k * r m : ℕ) : ℝ) ≤ R * (m * h m * depth A (h m)) := by
    filter_upwards [hh.radius_upper hC hA ht k] with m hu
    simpa only [R, r, depth, mul_assoc] using hu
  have hlarge := hrt.eventually (htr.and (eventually_gt_atTop 0))
  have hcut := cutoff_decay hh hc hγ (3 + ε)
  have hq' := absorb_depth hh hε A (q + (3 + ε))
  have hp' := absorb_depth hh hε A (p + (3 + ε))
  filter_upwards [hm, hadj, hl, eventually_forall_ge_atTop.mpr
    (hl.and (hupper.and (hfits.and (hlarge.and (hcut.and (hq'.and hp'))))))]
    with n hmirror ha hn hgood m hnm hmn P
  obtain ⟨hm', hu, hs, ⟨huse, hr⟩, he, hq'', hp''⟩ := hgood m hnm
  have hpair := ha m hnm hmn
  have hle : 2 * r m ≤ k * r m := Nat.mul_le_mul_right _ (by unfold k; omega)
  obtain ⟨hX, hi, hd, hz⟩ := hpair.difference hA hC.le hK.le hq hn hm' hle hr P
  have hD := depth_one hA hpair.fine (hpair.decrease.trans hpair.coarse)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpair.fine.le
    hpair.decrease (half_pos hε).le) hG.le)
  refine weighted_transfer hε hpair.fine hD (mul_pos (by norm_num) hK)
    hH hR hp hF (hpair.positive.trans_le hnm) hr hu hz he hq'' hp'' ?_
    (huse m hs _ hX hi hd)
  intro s h₁ h₂
  have hb' : b * r m ≤ k * r m := Nat.mul_le_mul_right _ (by unfold k; omega)
  exact hmirror m hnm hmn P s (hb'.trans (by omega)) h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh
end
