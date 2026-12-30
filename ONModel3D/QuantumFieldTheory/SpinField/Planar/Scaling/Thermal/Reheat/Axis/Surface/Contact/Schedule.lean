module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Step
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Arm.Path

/-! A bounded measured secant gives an actual arm law and finite
contact on the normalized net, with all comparisons on one mesh.
Use a measured rectangle and finite arms before taking any
quiet limit. One price gives the dyadic recursion at every regular
radius, with a constant independent of the thermal realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact

open Filter Set MeasureTheory Real
open Equator.Window.Pulse
open Equator.Loop.Time
open UniqueCFT.Geometry.Wedge (Net)
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Entropy.PulseWord UniqueCFT.Entropy.PulseWord.Path
open UniqueCFT.Entropy.FiniteArm (FiniteContact)
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {b : ℕ → Length.Band} {t x : ℕ → ℝ} {U : Ultrafilter ℕ}
    {α s h z A : ℝ} {e : ℝ → ℝ}

theorem ArmLimit.order (he : ArmLimit b t U x e) : OrderedArm (fun v => e v / v) := by
  have hold (v : ℝ) (hv : 0 < v) := he hv (fun _ => v) tendsto_const_nhds
  refine ⟨fun v hv => ge_of_tendsto ((hold v hv).div_const v)
    (.of_forall fun i => (ordered (b i) (t i+x i)).nonneg v hv),?_,?_⟩
  · intro u hu v hv huv
    exact le_of_tendsto_of_tendsto ((hold v hv).div_const v) ((hold u hu).div_const u)
      (.of_forall fun i => (ordered (b i) (t i+x i)).secant hu hv huv)
  intro u hu v hv huv
  change u * (e u / u) ≤ v * (e v / v)
  rw [mul_div_cancel₀ _ (ne_of_gt hu),mul_div_cancel₀ _ (ne_of_gt hv)]
  exact he.mono hu hv huv

theorem ArmLimit.difference (he : ArmLimit b t U x e) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) : 0 ≤ e u + e v - e (u+v) := by
  have hw := add_pos hu hv
  have hl := (le_div_iff₀' hu).mp (he.order.secant hu hw (le_add_of_nonneg_right hv.le))
  have hr := (le_div_iff₀' hv).mp (he.order.secant hv hw (le_add_of_nonneg_left hu.le))
  have h := add_le_add hl hr
  rw [← add_mul,mul_div_cancel₀ _ hw.ne'] at h
  exact sub_nonneg.mpr h

variable (hc : Upper b Ω N t U s) (hx : Tendsto x U (𝓝 s)) (he : ArmLimit b t U x e)

include hc hx he

theorem Upper.network {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    netContact Ω (planeNet N) (exp s) (u*exp s) (v*exp s) ≤ e u + e v - e (u+v) := by
  rw [netContact_eq _ _ _ (by positivity) (by positivity)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hc x hx e he u v hu hv)).trans_eq
    (ENNReal.toReal_ofReal (he.difference hu hv))

theorem Upper.finite [TopologicalSpace.SeparableSpace H] (hΩ : ‖Ω‖ = 1)
    (hn : StraightNet Ω (planeNet (Lower.Scale.units N s)) 1) :
    FiniteContact (Lower.Scale.units N s) Ω 1 := by
  have h (u : ℝ) (hu : 0 < u) : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧
      ∀ v : ℝ, 0 < v → cutContact Ω (planeNet (Lower.Scale.units N s)) 1 0 u v ≤ D := by
    refine ⟨ENNReal.ofReal (e u),ENNReal.ofReal_ne_top,fun v hv => ?_⟩
    rw [Lower.Scale.cut]
    apply (hc x hx e he u v hu hv).trans
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mpr
      (add_le_add le_rfl (he.mono hv (add_pos hu hv) (le_add_of_nonneg_left hu.le))))
  refine ⟨FiniteArm.Law.of_net hn hΩ h,?_⟩
  intro u v hu hv
  obtain ⟨D,hD,hd⟩ := h u hu
  exact ne_top_of_le_ne_top hD (hd _ hv)

theorem Upper.raw {hh : 0 < h} (ht : Lower.Trial Ω N α s z A h hh) :
    Lower.Word.Raw α z e A h hh := by
  intro ε hε
  obtain ⟨G,a,ι,c,d,hg,hl,hr,ha,hf,hcut,hstep⟩ := ht ε hε
  let f := fun p q => (d p q).toReal
  let σ := Rail.speed hh hε.1 (Lower.Word.quarter hε)
  have hd : MergeLaw f := hr.mergeLaw_toReal ha hf
  have hext : ∀ u p q v : Path, f p q ≤ f (u ++ p) (q ++ v) :=
    fun _ _ _ _ => ENNReal.toReal_mono (hf _ _) (cut_extension hr ha _ _ _ _)
  have hcuts (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
      f (flats m) (flats n) ≤ e (4*h*m) + e (4*h*n) - e (4*h*m + 4*h*n) :=
    (hcut m n hm hn).trans (hc.network hx he (by positivity) (by positivity))
  have hm := Lower.Word.motion hd hstep (a.correction_flat σ) hext hcuts hh
  refine ⟨f,a.correction σ,G,a,hd,hstep.full,
    Lower.Word.growth hh hε (he.order) hm (a.original σ),a.correction_flat σ,
    ?_,hext,a.original σ,hl,hg⟩
  intro m hm
  have h₁ := hcuts 1 m (by decide) hm
  rw [Nat.cast_one,mul_one,mul_right_comm 4 h (m:ℝ),
    show 4*h + 4*m*h = 4*((m:ℝ)+1)*h by ring] at h₁
  exact h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact
end

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact

open Filter Real Set MeasureTheory
open Equator.Loop.Time
open Equator.Loop.Time.Lower.Scale
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Entropy.FiniteArm (FiniteContact)
open PulseWord.Algebra
open scoped Topology

universe w

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {G : Ground H} {K : Kinematics G} {D : CutData K.system}
    {z Z h τ k α : ℝ}

def LineBound (G : Ground H) (z : ℝ) : Prop :=
  (z : EReal) ≤ limsup (Equator.Window.Pulse.Line.rate
    (Lower.Rectangle.probes G.vacuum (planeNet G.net))) atTop

private theorem rail (b : LineBound G z)
    (p : WindowData D) (R : RailMotion G.net G.vacuum 1) (ha : 0 < α)
    (hZ : 0 ≤ Z) (hb : Lower.ProbePrice G Z) (hf : FiniteContact G.net G.vacuum 1)
    (hg : ∀ w, GoodTube (planeNet G.net) 1 (duration h w)) (σ : Speed 1 h τ k) :
    AtStep G.vacuum G.net α z (Pressure.Budget.weight * Z) σ := by
  let v := vacuum p.unit
  let d := p.schedule v R
  have hq := p.fixed_quote v d hZ hb
  let u := R.frames K.system h τ k
  have ht := path_tests (S := K.system) p.unit G.locality p.planar p.rigid
    p.horizontal p.propagate σ
  have c : DiskSeam u 1 := seam D p.planar p.propagate p.horizontal p.annular p.cover
    (Pressure.Budget.reflection K) R σ (hg []) ht
  have hj := σ.gluing p.propagate p.cover u
  have hr : (spatialGain G.vacuum).Represents G.vacuum := spatialRepresents p.unit
  have hd : TubeDuality G.net σ := p.toPlatformData.tube_of_split d v hr p.annular p.cover σ R hg
  refine ⟨v,d,_,hq,u,c,R,?_,?_,hr,hj,hd,?_⟩
  · intro j
    simpa only [abs_zero,mul_zero,exp_zero,mul_one] using
      Equator.Loop.Time.Lower.Scale.growth (mul_nonneg Pressure.Budget.weight_pos.le hZ)
        ha (by positivity : 0 < 2*(2:ℝ)^j) 0
  · obtain ⟨C,hC,he⟩ := p.exterior
    exact (Lower.Rectangle.physical_detector d v hq p.planar p.rigid p.boosts hC he).line zero_lt_one
      (Lower.Rectangle.physical_copies v.unit v.finite p.planar p.rigid hC he) b
  · exact actual_stages D p.toPlatformData p.thin p.split p.cover v R d σ c hf hj hd hg
      (p.local_test v _)

variable {b : ℕ → Length.Band} {t x : ℕ → ℝ} {U : Ultrafilter ℕ}
    {s : ℝ} {e : ℝ → ℝ}

def cost (Z : ℝ) := 5 * (196608 * (Pressure.Budget.weight * Z))

theorem recursion (q : Source G) (hZ : 0 ≤ Z) (hb : Lower.ProbePrice (ground G s) Z)
    (hs : Upper b G.vacuum G.net t U s) (hz : LineBound (ground G s) z)
    (hg : ∀ (n : ℕ) (w : PulseWord.Path),
      GoodTube (planeNet (units G.net s)) 1 (duration ((1/2:ℝ)^n) w))
    (hx : Tendsto x U (𝓝 s)) (he : ArmLimit b t U x e) :
    Lower.Recursion (1/128) z e (cost Z) := by
  have hn := straight q.unit q.planar q.rigid (q.circles _ (exp_pos s))
  have hf := hs.finite hx he q.unit hn
  have ha : (1/128:ℝ) ∈ Ioo (0:ℝ) (1/64) := by constructor <;> norm_num
  have hw := Pressure.Budget.weight_pos
  have hm : 0 ≤ Pressure.Budget.weight * Z := mul_nonneg hw.le hZ
  intro n d hd
  have hd' : 0 < d := by unfold d; positivity
  have ht : Lower.Trial.{w,w} G.vacuum G.net (1/128) s z (Pressure.Budget.weight * Z) d hd' := by
    apply trial hd' hf
    exact fun _ _ => rail hz (q.windows s) (q.rail s) ha.1 hZ hb hf (hg n) _
  have a := Lower.Word.step_of_raw ha ⟨hd',hd⟩ hm (hs.raw hx he ht)
  exact a.bound ha ⟨hd',hd⟩ (by positivity) fun v hv => by
    simpa only [zero_mul] using (le_div_iff₀ hv).mp (he.order.nonneg v hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact
end
