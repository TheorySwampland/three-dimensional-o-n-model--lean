module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Transform

/-! Analytic magnetic weights pay for each decrease in unit size. The weight identity includes arbitrary surrounding words, even after transport to a new pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension

open Filter Metric Finset
open scoped Classical Topology

variable {r s : ℝ} {z : ℂ} {x : ℝ}

open Network Network.Flow Network.Flow.Mark
open Scaling.Selection.Letter.Period.Magnetic.Print (change)

variable {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {t : Grade.Gain F o}
    {η : Wide} {Y : ℝ → Table.Map F.Tone} {D : ℝ → ((κ → ℝ) →L[ℝ] κ → ℝ)}
    {δ : ℝ → ℝ} {Δ : ℝ}

open Spherical Spherical.Mixed Spherical.Mixed.Terminal
open Scaling.Selection.Letter.Period.Magnetic.Print (Aligned)
open Critical (Spacing)

variable {b : Book κ} {C A : ℝ} {ι : Type*} {ℓ : Filter ι} [ℓ.NeBot] {u : ι → ℝ}
    {v w : Atlas.Space}

def multiplier (d : Curve r) (f : Leg → Spacing) (y : Leg) :=
  power (y.2.1.val / (f y).val) d

theorem multiplier_read (d : Curve r) (f : Leg → Spacing) (y : Leg) (x : ℝ) :
    read x (multiplier d f y) = magnify (read x d) f y :=
  read_power (div_pos y.2.1.property (f y).property) d x

namespace Input

variable (e : Input t η Y D δ Δ r)

theorem changes (hf : Fit F) (hu : Tendsto u ℓ (𝓝[≠] 0))
    (hp : ∀ᶠ i in ℓ, ∃ p : Grade.Sample t b η C A Δ, Matches Y D δ (u i) p)
    (v w : Atlas.Space) (f : Leg → Spacing) :
    Changes (induced e.L v w) f (multiplier e.d f) := by
  intro y a
  induction a using AddMonoidAlgebra.induction_on with
  | of m =>
    change induced e.L v w ((AddMonoidAlgebra.single m 1) * token (Curve r) y) =
      induced e.L v w ((AddMonoidAlgebra.single m 1) * _)
    rw [mul_smul_comm,map_smul,smul_eq_mul]
    refine sampled e.pos hu ?_
    filter_upwards [hp,e.small hu] with i hi hx
    obtain ⟨p,hp⟩ := hi
    have ha := translated (e.aligned hf p hp.1 hp.2.1 hx) v w
    have he := induced_changes p.K p.δ f v w y (AddMonoidAlgebra.single m 1)
    rw [mul_smul_comm,map_smul,smul_eq_mul] at he
    rw [map_mul (read (r := r) (u i)),token_read ha,token_read ha,multiplier_read,e.real _ hx,← hp.1]
    exact he
  | add _ _ hx hy => rw [add_mul,add_mul,map_add,map_add,hx,hy]
  | smul _ _ hx => rw [smul_mul_assoc,smul_mul_assoc,map_smul,map_smul,hx]

theorem multiplier_le (hz : z ∈ domain r) {a : ℝ} (ha : 1 ≤ a) (ha' : a ≤ 16) (y : Leg) :
    ‖point z (multiplier e.d (snap F a) y)‖ ≤ Mixed.Magnetic.bound F Δ := by
  have hp := (snap F a y).property
  obtain ⟨h₁,h₂⟩ := snap_range F (zero_lt_one.trans_le ha) y
  have hd : 1 ≤ y.2.1.val/(snap F a y).val := ha.trans ((le_div_iff₀ hp).mpr h₁)
  have hb : y.2.1.val/(snap F a y).val ≤ 16*F.period :=
    ((div_le_iff₀ hp).mpr h₂).trans (mul_le_mul_of_nonneg_right ha' F.period_pos.le)
  exact norm_power_le hd hb (le_max_left ..) e.d ((e.upper z hz).trans (le_max_right ..))

end Input

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
