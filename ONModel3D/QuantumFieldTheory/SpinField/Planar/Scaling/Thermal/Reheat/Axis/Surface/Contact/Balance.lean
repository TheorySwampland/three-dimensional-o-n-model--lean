module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rectangle.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Ray.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rectangle.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Contact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An arbitrarily short arm at a nearby radius suffices. Its secant
dominates every fixed positive arm once the radius sequence is chosen.
A nearby good price suffices at every radius where the measured
finite contact transfers. The upper bound is taken before passing
from extended to real entropies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact

open Filter MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Equator.Window.Pulse
open Equator.Rigid.Special.Axis.MagneticNet.Ray (slow_index)
open scoped Topology

variable {b : ℕ → Length.Band} {t : ℕ → ℝ} {U : Ultrafilter ℕ} {s z : ℝ}

def gap (β : Length.Band) (v x : ℝ) :=
  Tube.arm (entropy β) v x / v - pairLog (entropy β) x

def Calm (b : ℕ → Length.Band) (t : ℕ → ℝ) : Prop :=
  ∀ s δ : ℝ, 0 < δ → δ ≤ 1 → ∃ v ∈ Ioc (0:ℝ) δ,
    ∀ᶠ i in atTop, ∃ y ∈ Icc s (s+δ), gap (b i) v (t i+y) ≤ δ

def ArmLimit (b : ℕ → Length.Band) (t : ℕ → ℝ) (U : Ultrafilter ℕ)
    (x : ℕ → ℝ) (e : ℝ → ℝ) : Prop :=
  ∀ {v : ℝ}, 0 < v → ∀ w : ℕ → ℝ, Tendsto w U (𝓝 v) →
    Tendsto (fun i => Tube.arm (entropy (b i)) (w i) (t i + x i)) U (𝓝 (e v))

theorem calm_of_integrals
    (h : ∀ s δ : ℝ, 0 < δ → δ ≤ 1 → ∃ v ∈ Ioc (0:ℝ) δ, ∀ᶠ i in atTop,
      IntervalIntegrable (fun y => gap (b i) v (t i+y)) volume s (s+δ) ∧
        (∫ y in s..s+δ, gap (b i) v (t i+y)) < δ*δ) : Calm b t := by
  intro s δ hd h₁
  obtain ⟨v,hv,hi⟩ := h s δ hd h₁
  refine ⟨v,hv,?_⟩
  filter_upwards [hi] with i hq
  by_contra! hn
  have hm := intervalIntegral.integral_mono_on (le_add_of_nonneg_right hd.le)
    (intervalIntegrable_const (c := δ)) hq.1 fun y hy => (hn y hy).le
  rw [intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul] at hm
  exact hm.not_gt hq.2

theorem ordered (β : Length.Band) (u : ℝ) :
    OrderedArm (fun v => Tube.arm (entropy β) v u / v) :=
  OrderedArm.of_concave (e := fun v => Tube.arm (entropy β) v u) (by simp [Tube.arm])
    (Tube.arm_mono (strip β) u) (Tube.arm_concave (strip β) u)

theorem Calm.radius (h : Calm b t) (s : ℝ) :
    ∃ x : ℕ → ℝ, Tendsto x atTop (𝓝 s) ∧ ∀ v > (0:ℝ), ∀ ε > (0:ℝ),
      ∀ᶠ i in atTop, gap (b i) v (t i+x i) ≤ ε := by
  let δ (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hd (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have h₁ (n : ℕ) : δ n ≤ 1 :=
    (div_le_one (by positivity)).mpr (le_add_of_nonneg_left n.cast_nonneg)
  have hl : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose u hu hi using fun n => h s _ (hd n) (h₁ n)
  obtain ⟨k,hk,hp⟩ := slow_index hi
  classical
  let x (i : ℕ) := if hy : ∃ y ∈ Icc s (s+δ (k i)), gap (b i) (u (k i)) (t i+y) ≤ δ (k i)
    then hy.choose else s
  have hx : ∀ᶠ i in atTop, x i ∈ Icc s (s+δ (k i)) ∧
      gap (b i) (u (k i)) (t i+x i) ≤ δ (k i) := by
    filter_upwards [hp] with i hy
    simp only [x,dite_eq_left hy]
    exact hy.choose_spec
  have hδ := hl.comp hk
  refine ⟨x,?_,fun v hv ε he => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [Function.comp_apply,add_zero] using hδ.const_add s) (hx.mono fun _ h => h.1.1)
      (hx.mono fun _ h => h.1.2)
  · filter_upwards [hx,hδ.eventually_le_const hv,hδ.eventually_le_const he] with i hi hv' he'
    have hm := (ordered (b i) (t i+x i)).secant (hu (k i)).1 hv ((hu (k i)).2.trans hv')
    exact (sub_le_sub hm le_rfl).trans (hi.2.trans he')

theorem arm_limit {x : ℕ → ℝ} {u K : ℝ} (hu : 0 < u)
    (hk : ∀ᶠ i in U, Tube.arm (entropy (b i)) u (t i+x i) / u ≤ K) :
    ∃ e : ℝ → ℝ, ArmLimit b t U x e := by
  let F (v : ℝ) (i : ℕ) := Tube.arm (entropy (b i)) v (t i+x i)
  let e (v : ℝ) := limUnder U (F v)
  have fixed (v : ℝ) (hv : 0 < v) : Tendsto (F v) U (𝓝 (e v)) := by
    have hb : ∀ᶠ i in U, F v i ∈ Icc (0:ℝ) (v * max K (u*K/v)) := by
      filter_upwards [hk] with i hi
      have a := ordered (b i) (t i+x i)
      refine ⟨?_,(div_le_iff₀' hv).mp (a.bound hu hi hv)⟩
      simpa only [zero_mul] using (le_div_iff₀ hv).mp (a.nonneg v hv)
    obtain ⟨q,_,hq⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map (F v)) hb
    exact tendsto_nhds_limUnder ⟨q,hq⟩
  refine ⟨e,?_⟩
  intro v hv w hw
  have hl := fixed v hv
  have hb := (tendsto_iff_dist_tendsto_zero.mp hw).mul (hl.div_const v)
  rw [zero_mul] at hb
  have hd := hb.add (tendsto_iff_dist_tendsto_zero.mp hl)
  rw [zero_add] at hd
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hd)
  filter_upwards [hw.eventually_const_lt hv] with i hi
  exact (dist_triangle _ (F v i) _).trans
    (add_le_add (Equator.Arm.variation (strip (b i)) (t i+x i) hv hi) le_rfl)

theorem ArmLimit.mono {x : ℕ → ℝ} {e : ℝ → ℝ} (h : ArmLimit b t U x e) :
    MonotoneOn e (Ioi 0) := by
  intro v hv w hw hvw
  exact le_of_tendsto_of_tendsto (h hv (fun _ => v) tendsto_const_nhds)
    (h hw (fun _ => w) tendsto_const_nhds)
    (.of_forall fun i => Tube.arm_mono (strip (b i)) (t i+x i)
      (mem_Ici.mpr (le_of_lt hv)) (mem_Ici.mpr (le_of_lt hw)) hvw)

theorem Calm.arm (h : Calm b t) (hU : (U : Filter ℕ) ≤ atTop)
    (hz : Rectangle.Limit b t U s z) :
    ∃ (x : ℕ → ℝ) (e : ℝ → ℝ), Tendsto x U (𝓝 s) ∧ ArmLimit b t U x e ∧
      MonotoneOn e (Ioi 0) ∧ ∀ v > (0:ℝ), e v ≤ v*z := by
  obtain ⟨x,hx,hgap⟩ := h.radius s
  have ht := hx.mono_left hU
  have hstrip := hz x ht
  have hq : ∀ᶠ i in U, Tube.arm (entropy (b i)) 1 (t i+x i) / 1 ≤ z+1+1 := by
    filter_upwards [(hgap 1 one_pos 1 one_pos).filter_mono hU,
      hstrip.eventually_lt_const (lt_add_one z)] with i hi hi'
    unfold gap at hi
    linarith only [hi,hi']
  obtain ⟨e,he⟩ := arm_limit one_pos hq
  refine ⟨x,e,ht,he,he.mono,fun v hv => ?_⟩
  refine (div_le_iff₀' hv).mp (le_of_forall_pos_le_add fun ε hε => ?_)
  refine le_of_tendsto_of_tendsto ((he hv (fun _ => v) tendsto_const_nhds).div_const v)
    (hstrip.add_const ε) ?_
  filter_upwards [(hgap v hv ε hε).filter_mono hU] with i hi
  exact (sub_le_iff_le_add.mp hi).trans_eq (add_comm _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact
end

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact

open Filter MeasureTheory Set Real
open Equator.Loop.Time
open UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Geometry.Wedge (Net)
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω : H} {N : Net H} {b : ℕ → Length.Band}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Filter Light.Index} [V.NeBot] {s z C d : ℝ}

def Upper (b : ℕ → Length.Band) (Ω : H) (N : Net H) (t : ℕ → ℝ) (U : Ultrafilter ℕ) (s : ℝ) : Prop :=
  ∀ (x : ℕ → ℝ), Tendsto x U (𝓝 s) → ∀ (e : ℝ → ℝ), ArmLimit b t U x e →
    ∀ u v : ℝ, 0 < u → 0 < v →
      cutContact Ω (planeNet N) (exp s) 0 (u*exp s) (v*exp s) ≤
        ENNReal.ofReal (e u + e v - e (u+v))

theorem Upper.bound (h : Upper b Ω N t U s) (hc : Calm b t)
    (hU : (U : Filter ℕ) ≤ atTop) (hz : Rectangle.Limit b t U s z) :
    ContactBound Ω (planeNet (Lower.Scale.units N s)) 1 z := by
  obtain ⟨x,e,hx,he,hm,hb⟩ := hc.arm hU hz
  intro u v hu hv
  rw [Lower.Scale.cut]
  refine (h x hx e he u v hu hv).trans (ENNReal.ofReal_le_ofReal ?_)
  rcases le_total u v with h | h
  · rw [min_eq_left h]
    have ha : e v ≤ e (u+v) :=
      hm hv (add_pos hu hv) (le_add_of_nonneg_left hu.le)
    linarith only [ha,hb u hu]
  · rw [min_eq_right h]
    have ha : e u ≤ e (u+v) :=
      hm hu (add_pos hu hv) (le_add_of_nonneg_right hv.le)
    linarith only [ha,hb v hv]

theorem spacetime [TopologicalSpace.SeparableSpace H] (q : Source G)
    (hc : Calm b t) (a : Rectangle.Strips b C d)
    (hprice : Price b t U) (hU : (U : Filter ℕ) ≤ atTop)
    (ht : Tendsto t U atTop) (hv : V ≤ Light.mesh U)
    (hp : Pairs b G.vacuum (planeNet G.net) t V)
    (he : Enlargement b G.vacuum (planeNet G.net) t V)
    (hu : ∀ᵐ s : ℝ, Upper b G.vacuum G.net t U s) :
    Nonempty (Spacetime G) := by
  apply q.spacetime
  filter_upwards [hu] with s hs
  obtain ⟨z,hz,hl⟩ := a.limit t U s
  exact ⟨z,hz,hs.bound hc hU hl,Rectangle.lower a hprice ht hv q.unit q.planar hp he hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact
end
