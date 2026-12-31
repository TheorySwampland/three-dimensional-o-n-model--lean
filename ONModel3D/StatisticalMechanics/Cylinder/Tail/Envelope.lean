module

public import ONModel3D.StatisticalMechanics.Cylinder.Tail.Kernel
public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Estimate
import ONModel3D.StatisticalMechanics.Cylinder.Tail.Cutoff
import ONModel3D.StatisticalMechanics.Cylinder.Scatter.Period
import ONModel3D.StatisticalMechanics.Cylinder.Selected.Result
import Mathlib.Tactic

/-! Truncate the box construction before estimating the cost of the
exceptional direction. The threshold in the total field may depend on
the requested power but is common to all displacements and all axes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Tail

open MeasureTheory Filter Real
open High (Torus)
open Displacement (separation)

variable {N L a b d : ℕ+} {β B c δ : ℝ} {P r : ℕ}

/-- The upper bound on the per-site field is fixed before the power q.
Only the lower bound on total field depends on q. -/
def Band (N : ℕ+) (β : ℝ) (P : ℕ) (h₀ : ℝ) : Prop :=
  ∀ q : ℕ, ∃ C K : ℝ, 0 < C ∧ 1 ≤ K ∧
    ∀ᶠ L : ℕ+ in atTop, ∀ a b d : ℕ+, Selected.Size P L a b d →
      ∀ h : ℝ, 0 ≤ h → h ≤ h₀ → C * Real.log L.val ≤ h * Fintype.card (Torus a b d) →
        Decay N a b d β h q K

theorem Band.envelope {h₀ : ℝ} (h : Band N β P h₀) (hh : 0 < h₀) (q : ℕ) :
    Envelope N β P q := by
  obtain ⟨C,K,hC,hK,he⟩ := h q
  exact ⟨C,K,h₀,hC,hK,hh,he⟩

private theorem separation_le (hs : Selected.Size P L a b d) (z : Torus a b d) :
    separation z ≤ P * L.val := by
  have he (n : ℕ+) (hn : n.val ≤ P*L.val) (i : ZMod n.val) :
      i.valMinAbs.natAbs ≤ P * L.val :=
    (ZMod.natAbs_valMinAbs_le _).trans ((Nat.div_le_self ..).trans hn)
  exact max_le (he _ hs.ua _) (max_le (he _ hs.ub _) (he _ hs.ud _))

private theorem absorb {u e d c B A w H k : ℝ} {q : ℕ} (hd : 0 < d) (hB : 0 < B)
    (hA : 0 < A) (hu : u ≤ B * exp (-c*k) + exp (B*k) * e) (he : e ≤ A * exp (-w*H))
    (hc : (q:ℝ)*log d ≤ c*k) (hw : (q:ℝ)*log d + B*k ≤ w*H) :
    d^q * u ≤ B + A := by
  have ha : d^q = exp (q*log d) := by rw [← log_pow,exp_log (pow_pos hd _)]
  have hb : exp (q*log d) * exp (-c*k) ≤ 1 := by
    rw [← exp_add,exp_le_one_iff]
    linarith only [hc]
  have hz : exp (q*log d) * (exp (B*k) * exp (-w*H)) ≤ 1 := by
    rw [← exp_add,← exp_add,exp_le_one_iff]
    linarith only [hw]
  rw [ha]
  refine (mul_le_mul_of_nonneg_left (hu.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left he (exp_pos _).le))) (exp_pos _).le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hb hB.le,mul_le_mul_of_nonneg_left hz hA.le]

theorem of_estimate (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (hr : 1 ≤ r) (hc : 0 < c) (hB : 0 < B) (hδ : 0 < δ)
    (ht : Posterior.Estimate N β P r c B δ) :
    ∃ h₀ > (0:ℝ), h₀ ≤ 1 ∧ Band N β P h₀ := by
  obtain ⟨A,w,h₀,hA,hw,hh₀,hv⟩ := Selected.vector hN hβ hm P hδ
  refine ⟨min h₀ 1,lt_min hh₀ one_pos,min_le_right ..,fun q => ?_⟩
  obtain ⟨C,hC,D,hD,hd⟩ := cutoff P r q hc hB hw
  let K := max 1 (max ((D:ℝ)^q * 2) (B+A))
  refine ⟨C,K,hC,le_max_left ..,?_⟩
  filter_upwards [hv,tendsto_PNat_val_atTop_atTop.eventually_ge_atTop P] with
    L hv' hL a b d hs h hh hu hH v hs' x y
  rcases le_or_gt D (separation (y-x)) with hf|hf
  · obtain ⟨m,hm,hm',hk⟩ := hd hf hL (separation_le hs _)
    obtain ⟨R,k,U,hu',hk₁,hk₂,hR,hi,hy⟩ := Scatter.period hs hr hm hm'
    obtain ⟨hl,hl'⟩ := hk k hk₁ hk₂
    have hD' := hD.trans hf
    rw [weight,max_eq_right (by exact_mod_cast hD')]
    refine (absorb (Nat.cast_pos.mpr hD') hB hA
      (ht hs hu' hR hi hh (hu.trans (min_le_right ..)) v hs' x y hy)
      (hv' a b d hs h hh (hu.trans (min_le_left ..))) hl
      (hl'.trans (mul_le_mul_of_nonneg_left hH hw.le))).trans ?_
    exact (le_max_right ..).trans (le_max_right ..)
  · have hd' : weight (y-x) ≤ D := max_le (by exact_mod_cast hD) (Nat.cast_le.mpr hf.le)
    exact (mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans (weight_ge _)) hd' q)
      (kernel_bound hβ.le hh _ _ hs' x y) (kernel_nonneg ..) (by positivity)).trans
        ((le_max_left ..).trans (le_max_right ..))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Tail
end
