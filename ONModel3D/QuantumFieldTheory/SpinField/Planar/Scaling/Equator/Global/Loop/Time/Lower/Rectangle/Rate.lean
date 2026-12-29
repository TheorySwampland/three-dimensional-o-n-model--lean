module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Line
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One-sided physical rectangle transfer gives the limiting strip rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Rectangle

open Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b C K d θ N D : ℝ}

open Filter Window.Pulse
open scoped Topology

variable {l : Filter ℕ} {M : ℕ → ℝ} {Q : ℝ → ℝ → ℝ → Prop} {z y : ℝ}

/-- A unit of slack suffices for each fixed pair and gap. The
strict inner margins are chosen before the lattice scale grows. -/
def Reaches (S : Finset Sweep.Site → ℝ) (M : ℕ → ℝ) (l : Filter ℕ)
    (Q : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ D : ℝ, 16 ≤ D → ∀ θ ∈ Ioc (0:ℝ) (1/8), ∀ y : ℝ,
    (∀ᶠ i in l, y + 1 ≤ inner S (M i) D θ) → ∃ v : ℝ, Q D (D^2) v ∧ y < v

private theorem margin (K : ℝ) (hy : y < z) :
    ∃ θ ∈ Ioc (0:ℝ) (1/8), y + 8*θ*K < z := by
  have ht := ((((tendsto_id : Tendsto (fun θ : ℝ => θ) (𝓝 0) (𝓝 0)).const_mul 8).mul_const K).const_add y)
  rw [mul_zero,zero_mul,add_zero] at ht
  exact ((show ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ∈ Ioc (0:ℝ) (1/8) from
    Ioc_mem_nhdsGT (by norm_num)).and
    ((ht.eventually_lt_const hy).filter_mono nhdsWithin_le_nhds)).exists

theorem large (hs : StripEntropy S b) (he : BufferedExterior S C d)
    (hp : SeparatedStrips S C d) (hc : StripPartition S C d)
    (hx : ∀ t, pairLog S t ∈ Icc 0 K) (hk : 0 ≤ K) (hC : 0 ≤ C)
    (hM : Tendsto M l atTop)
    (hz : Tendsto (fun i => M i * stripGap S (2*M i)) l (𝓝 z))
    (hr : Reaches S M l Q) (hy : y < z) :
    ∀ᶠ D : ℝ in atTop, ∃ v, Q D (D^2) v ∧ y * D^2 < v := by
  obtain ⟨θ,hθ,hz'⟩ := margin K hy
  obtain ⟨w,hw,hw'⟩ := exists_between hz'
  let B := K + 36*C + 8*C/θ
  have hb : Tendsto (fun D : ℝ => (B+1)/D) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_ge_atTop 16,hb.eventually_lt_const (sub_pos.mpr hw)] with D hD hd'
  have hD' : 0 < D := by linarith only [hD]
  have hB := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hD').mp hd').le hD'.le
  refine hr _ hD θ hθ _ ?_
  filter_upwards [hM.eventually_gt_atTop 0,(hM.const_mul_atTop hθ.1).eventually_ge_atTop d,
    hz.eventually_const_lt hw'] with i hi hi' hz₀
  have h := measured hs he hp hc hx hk hC hi hD hθ hi'
  unfold B at hB
  linarith only [h,hD,hB,mul_le_mul_of_nonneg_right hz₀.le (sq_nonneg D)]

theorem rate (hs : StripEntropy S b) (he : BufferedExterior S C d)
    (hp : SeparatedStrips S C d) (hc : StripPartition S C d)
    (hx : ∀ t, pairLog S t ∈ Icc 0 K) (hk : 0 ≤ K) (hC : 0 ≤ C)
    (hM : Tendsto M l atTop)
    (hz : Tendsto (fun i => M i * stripGap S (2*M i)) l (𝓝 z))
    (hr : Reaches S M l Q) :
    (z : EReal) ≤ limsup (Line.rate Q) atTop := by
  refine le_trans ?_ (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault))
  refine (le_liminf_iff' (by isBoundedDefault) (by isBoundedDefault)).mpr fun x hx' => ?_
  obtain ⟨y,hxy,hy⟩ := EReal.exists_between_coe_real hx'
  filter_upwards [large hs he hp hc hx hk hC hM hz hr (EReal.coe_lt_coe_iff.mp hy),
    eventually_gt_atTop 0] with D h hD
  obtain ⟨v,hv,hl⟩ := h
  have hh := (lt_div_iff₀ (sq_pos_of_pos hD)).mpr hl
  exact hxy.le.trans ((EReal.coe_le_coe_iff.mpr hh.le).trans
    (le_iSup (fun w : {a : ℝ // Q D (D^2) a} => ((w.val / D^2 : ℝ) : EReal)) ⟨v,hv⟩))

end Rectangle

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
