module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Trace

/-! At each new order only the previous weighted germ at half the width is used. The ordinary Euler formula is evaluated after discounting this germ. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

open Letter.Period
open Magnetic.Germ (specialize sample sample_mul sample_const)
open Magnetic.Print (scaled)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries Filter
open scoped Topology Matrix

variable {κ τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {N : Tuning κ} {r : ℕ} {F : Frame κ} {o : F.Tables} {V : Family → ℝ}
    {s : F.Solvable τ N r o V} {t : Gain F o} (d : Reading t s.response)
    {Z I : Fin r → MvPowerSeries (Fin r) ℝ} {X : Family → MvPowerSeries (Fin r) ℝ}
    {η β : Wide} {x : (Fin r → ℝ) → Table.Map F.Tone} {M : ℕ}

open Joint.Arc

theorem along_smul {n : ℕ} (hn : n ≤ M) (φ : QuotientRing (Fin r) Z M →ₐ[ℝ] RealJet n)
    (a : ℝ) (x : Separated.Quotient Z M) :
    Separated.along hn φ (a • x) = a • Separated.along hn φ x :=
  map_smul (((UniqueCFT.Rigidity.Arc.realForm n).val).comp (Separated.evaluate hn φ)) a x

theorem Reading.flow_sample (h : η.val < β.val) (hx : AnalyticAt ℝ x 0)
    (h₀ : x 0 = F.slice t.sheet η.width) (Z : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (g : Fin r → ℝ) (i : F.Tone) :
    sample Z M (fun z => d.flow η.val β.val (x z) g i) =
      t.a^total i.val.val • sample Z M (fun z => s.flow η.val β.val (t.down (x z)) g i) := by
  obtain ⟨ρ,hρ,he⟩ := d.radius
  have ha := (Joint.Arc.flow_analytic s (η := η) (β := β) h).comp_of_eq
    ((t.down.analyticAt _).comp hx) (by rw [Function.comp_apply,h₀,t.down_slice])
  have hb : AnalyticAt ℝ (fun z => s.flow η.val β.val (t.down (x z)) g i) 0 :=
    ((Table.eval i).analyticAt _).comp (analytic_apply ha analyticAt_const)
  rw [← sample_scalar Z M _ hb]
  apply Slot.Grid.congr
  have ht := hx.continuousAt
  rw [ContinuousAt,h₀] at ht
  filter_upwards [ht.eventually (Metric.ball_mem_nhds _ hρ)] with z hz
  have hh := he η β.val h _ hz g
  rw [← s.flow_eq η h] at hh
  rw [← hh]
  change _ = t.a^total i.val.val * ((t.a⁻¹)^total i.val.val * d.flow η.val β.val (x z) g i)
  rw [inv_pow,mul_inv_cancel_left₀ (pow_ne_zero _
    (zero_lt_one.trans_le t.one).ne')]

include d in
set_option maxHeartbeats 900000 in
theorem Reading.available (hz : ∀ i, constantCoeff (Z i) = 0)
    (hX : ∀ (v : Wide) i, constantCoeff (scaled F X v.val i) = F.slice o v.width i)
    (hd : ∀ n, ∃ W, Bare s Z I X n W) (M : ℕ) : Joint.Tabulated Z M F (t.raised X) := by
  let Y (v : Narrow) := scaled F (t.raised X) v.val.val
  let p (v : Narrow) := F.slice t.sheet v.val.width
  have hy : ∀ v i, constantCoeff (Y v i) = p v i := fun v => t.constant_raised hX v.val
  have ht (n : ℕ) (h : ∀ v, Realized Z n (Y v) (p v)) (v : Narrow) :
      MeasuredDot Z (Y v) n := by
    intro ψ μ
    have hp := half_pos v.property.1
    have hlt := half_lt_self v.property.1
    let u : Narrow := ⟨⟨_,hp.le,hlt.le.trans v.val.le_one⟩,hp,hlt.le.trans v.property.2⟩
    obtain ⟨x,hx,h₀,hs⟩ := h u
    obtain ⟨φ,hφ⟩ := lower hz le_rfl ψ
    obtain ⟨W,hw⟩ := hd n
    have he := hw u.val v.val hp hlt v.property.2 (t.down ∘ x)
      ((t.down.analyticAt _).comp hx) (by rw [Function.comp_apply,h₀]; exact t.down_slice _)
      (t.down_sample (η := u.val) hx hs) n le_rfl φ ψ hφ
    let g := ((Separated.along le_rfl φ).mapMatrix W) *ᵥ fun j => Jet.dot n (specialize ψ (I j))
    let L (i : Fin r) (z : Fin r → ℝ) := d.flow u.val.val v.val.val (x z) (Pi.single i 1)
    have hl (i) : AnalyticAt ℝ (L i) 0 :=
      analytic_apply ((d.flow_analytic (η := u.val) (β := v.val) hlt).comp_of_eq hx h₀) analyticAt_const
    obtain ⟨y,h⟩ := tested (ψ := φ) hl g μ
    refine ⟨y,fun i => (h i).trans (congrArg μ ?_)⟩
    dsimp only [Y,L]
    rw [scaled_raised,map_smul,show ∀ (a : ℝ) (z : Jet ℂ (n+1)), Jet.dot n (a • z) = a • Jet.dot n z
      from fun a z => map_smul ((Jet.dot n).restrictScalars ℝ) a z,he,Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [d.flow_sample (η := u.val) (β := v.val) hlt hx h₀,along_smul,smul_mul_assoc]
    rfl
  intro v hv hv'
  exact tabulated hz (t.constant_raised hX v) (fun n _ => all_dot hz hy ht n ⟨v,hv,hv'⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain
end
