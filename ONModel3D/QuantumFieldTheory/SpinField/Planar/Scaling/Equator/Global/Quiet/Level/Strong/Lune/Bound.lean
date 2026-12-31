module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Lune.Display
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Lune.Jacobian
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Price
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Quarter
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Positivity

/-! An almost everywhere bound for the conditional term. Apply
Fubini to the measurable inequality after removing the slit choice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Lune

open Real Set Filter MeasureTheory
open Loop (patch)
open Loop.Time
open Loop.Ratio (radius)
open Refined.Latitude (belt widths)
open Refined.Table (annulus)
open UniqueCFT.Geometry (angleWidth)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.PulseWord.Algebra (Vacuum)
open Strong.Opening (Slit exterior frameCharge)
open Strong.Hinge (Paid)
open scoped ENNReal

def bill (ε : ℝ) (β : ℝ → ℝ) (z : ℝ × ℝ) := 3*ε + ∑ i : End, β (reading i.1 z)

theorem bill_measurable (ε : ℝ) {β : ℝ → ℝ} (hm : Measurable β) :
    Measurable (bill ε β) :=
  measurable_const.add (Finset.measurable_fun_sum _ fun i _ => hm.comp (measurable_reading i.1))

theorem bill_nonneg {ε : ℝ} {β : ℝ → ℝ} (he : 0 ≤ ε) (hn : ∀ u, 0 ≤ β u) (z : ℝ × ℝ) :
    0 ≤ bill ε β z :=
  add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hn _)

theorem patch_measurable : MeasurableSet patch := measurableSet_Ioo.prod measurableSet_Ioo

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {X : H} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {β : ℝ → ℝ} {b l ε w : ℝ} {z : ℝ × ℝ}
    [TopologicalSpace.SeparableSpace H]

local notation "𝓜" => planeNet G.net

def amount (G : Ground H) (X : H) (z : ℝ × ℝ) :=
  (info X (placed (planeNet G.net) (orbit z)) (Physical.outer (radius z))
    (Physical.inner (radius z))).toReal

theorem measurable_amount (m : Seamless 𝓜) (hx : ‖X‖ = 1) :
    Measurable (patch.indicator (amount G X)) := by
  apply measurable_of_restrict_of_restrict_compl patch_measurable
  · have he : patch.domRestrict (patch.indicator (amount G X)) = patch.domRestrict (amount G X) := by
      funext z
      exact indicator_of_mem z.property _
    rw [he]
    have hc (z : patch) : Crossed (Physical.outer (radius z)) (Physical.inner (radius z)) :=
      Refined.Table.pole_crossed (ratio_mem z.property)
    exact (Read.measurable_placed hx m hc
      ((Read.moving_arc (8*angleWidth) (20*angleWidth)).rotate (Circle.exp (-(π/4))))
      ((Read.moving_arc 0 (12*angleWidth)).rotate (Circle.exp (-(π/4))))).ennreal_toReal
  have he : patchᶜ.domRestrict (patch.indicator (amount G X)) = fun _ => 0 := by
    funext z
    exact indicator_of_notMem z.property _
  rw [he]
  exact measurable_const

omit [TopologicalSpace.SeparableSpace H] in
theorem paid_ae (ha : ∀ᵐ u : ℝ, u ∈ Hinge.zone → Paid X 𝓜 l (3000*b) u (β u)) :
    ∀ᵐ z : ℝ × ℝ, z ∈ patch →
      ∀ i, Paid X 𝓜 l (3000*b) (reading i z) (β (reading i z)) := by
  rw [← ae_restrict_iff' patch_measurable]
  refine ae_all_iff.mpr fun i => ?_
  have he := ae_of_ae_map (measurable_reading i).aemeasurable
    (ha.filter_mono (ae_mono (reading_map i)))
  filter_upwards [he,ae_restrict_mem patch_measurable] with z hz hp
  exact hz (curvature_mem i (angle_mem hp i))

theorem pointwise (q : Lower.Source G τ V) (hc : Corner.Circles G)
    (v : Vacuum X) (g : Vacuum G.vacuum)
    (he : Estimates X 𝓜 48 b ε) (hε : 0 ≤ ε)
    (hl : l ≤ 1/1000000) (hb : b ∈ smallWidth) (hh : 200*b ≤ l/1000000)
    (hz : z ∈ patch) (hw : w ∈ Ioo (4*b) (8*b))
    (hs : Strong.Opening.Slit 𝓜 (overlap z) (annulus z) Complex.re (depth z) 48 b w (reach b z.2))
    (hn : ∀ u, 0 ≤ β u) (ha : ∀ i, Paid X 𝓜 l (3000*b) (reading i z) (β (reading i z))) :
    amount G X z ≤ bill ε β z := by
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have hx := pole_cost m v g he (Chord.cyclic q hc) hε hz hb hw hs (frames m hz hb)
    (fun _ hx hr hd => ends hb hz hx hr hd)
  unfold amount
  refine le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hx.trans ?_))
    (ENNReal.toReal_ofReal (bill_nonneg hε hn z)).le
  rw [bill,ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun _ _ => hn _),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => hn _)]
  exact add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
    (ha i.1).apply (display hz hl hh i) (condition hz i))

theorem bounded (q : Lower.Source G τ V) (hc : Corner.Circles G) (hr : Corner.Rotations G ξ)
    (v : Vacuum X) (g : Vacuum G.vacuum)
    (he : Estimates X 𝓜 48 b ε) (hε : 0 ≤ ε)
    (hl : l ≤ 1/1000000) (hb : b ∈ smallWidth) (hh : 200*b ≤ l/1000000)
    (hm : Measurable β) (hn : ∀ u, 0 ≤ β u)
    (ha : ∀ᵐ u : ℝ, u ∈ Hinge.zone → Paid X 𝓜 l (3000*b) u (β u)) :
    ∀ᵐ z : ℝ × ℝ, z ∈ patch → amount G X z ≤ bill ε β z := by
  have hu : ∀ᵐ z : ℝ × ℝ, patch.indicator (amount G X) z ≤ bill ε β z := by
    have hp := paid_ae ha
    rw [Measure.volume_eq_prod] at hp ⊢
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le (measurable_amount ⟨q.planar,q.circles⟩ v.unit)
      (bill_measurable ε hm))]
    filter_upwards [Measure.ae_ae_of_ae_prod hp] with θ hθ
    by_cases ht : θ ∈ belt
    · filter_upwards [hθ,cuts q hr ht hb] with r h hcut
      by_cases hu : r ∈ widths
      · obtain ⟨w,hw,hs⟩ := hcut hu
        have hz : (θ,r) ∈ patch := ⟨ht,hu⟩
        rw [indicator_of_mem hz]
        exact pointwise q hc v g he hε hl hb hh hz hw hs hn (h hz)
      rw [indicator_of_notMem (show (θ,r) ∉ patch from fun h => hu h.2)]
      exact bill_nonneg hε hn _
    refine .of_forall fun r => ?_
    rw [indicator_of_notMem (show (θ,r) ∉ patch from fun h => ht h.1)]
    exact bill_nonneg hε hn _
  filter_upwards [hu] with z h hz
  rwa [indicator_of_mem hz] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Lune
end
