module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Law.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Law.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Shift.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Positive
import Mathlib.Tactic.FinCases

/-! On one grid, every low layer of a reading with vanishing curl is
closed. A priced gradient acts by the normalized raising block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open Filter Set Stress.Fixed
open Equator.Peak.Wall
open Equator.Peak.Wall.Width (output)
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Mixing (Priced borel)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Dose.Transport.Physical (Heats unitRadial)
open Thermal.Dose.Transport.Physical renaming radial → evolve
open UniqueCFT.Geometry.Wedge (Translation Motion Flow)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open scoped Topology

variable {u : Filter ℕ} {P : Fiber} {C : Frame P u}
    {N q : ℕ → ℕ} {X Y : ℕ → Observable} {R : ℕ → ℝ} {a t U : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {M : Translation H}
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {j : P.E →ₗᵢ[ℝ] H} {x y : H} {k : Fin 3}

open Thermal.Exclusion.Detection.Positive.Cross.Block (sub_near)
open Thermal.Exclusion.Wall.Separation.Patch.Analytic (borel_sub)
open Thermal.Exclusion.Delete.Exterior (radius_limit)

/-- One label for all planes at or beyond a fixed radius. -/
def Represents (C : Frame P u) (N : ℕ → ℕ) (j : P.E → H)
    (J : Conjugation H) (l : Flow (Motion H)) (p : ℝ → H →L[ℂ] H)
    (a : ℝ) (X : ℕ → Observable) (x : H) : Prop :=
  ∀ t ≥ a, Width.Reading C N j X t (output J l p t (evolve J l p (a/t) x))

theorem reading_sub (hx : Width.Reading C N j X t x) (hy : Width.Reading C N j Y t y)
    (hb : ∀ᶠ n in u, IsBoundedObservable (X n)) (hc : ∀ᶠ n in u, IsBoundedObservable (Y n)) :
    Width.Reading C N j (fun n => X n-Y n) t (x-y) := by
  obtain ⟨z,rfl,hz⟩ := hx
  obtain ⟨w,rfl,hw⟩ := hy
  refine ⟨z-w,map_sub j z w,fun q hq => (sub_near (hz q hq) (hw q hq)).congr' ?_⟩
  filter_upwards [hb,hc] with n hn hn'
  rw [borel_sub hn hn']

theorem Represents.sub (hx : Represents C N j J l p a X x) (hy : Represents C N j J l p a Y y)
    (hb : ∀ᶠ n in u, IsBoundedObservable (X n)) (hc : ∀ᶠ n in u, IsBoundedObservable (Y n)) :
    Represents C N j J l p a (fun n => X n-Y n) (x-y) := by
  intro t ht
  rw [map_sub,← Ray.plane_apply,map_sub]
  exact reading_sub (hx t ht) (hy t ht) hb hc

theorem Represents.smul (hx : Represents C N j J l p a X x)
    (hb : ∀ᶠ n in u, IsBoundedObservable (X n)) (r : ℝ) :
    Represents C N j J l p a (fun n => r • X n) (r • x) := by
  intro t ht
  obtain ⟨z,hz,hw⟩ := hx t ht
  refine ⟨r • z,?_,fun q hq => ?_⟩
  · rw [map_smul,hz,ContinuousLinearMap.map_smul_of_tower,← Ray.plane_apply,
      ← Ray.plane_apply,ContinuousLinearMap.map_smul_of_tower]
  refine (Source.lift_scale (hw q hq) (tendsto_const_nhds (x := r))).congr' ?_
  filter_upwards [hb] with n hn
  rw [borel_smul hn]

theorem grad_bounded {Z : Observable} (h : IsBoundedObservable Z) (s : ℝ) (i : Fin 3) :
    IsBoundedObservable (grad s Z i) := by
  rw [grad_apply]
  exact ((h.translate _).sub (h.translate _)).smul _

def CurlZero (u : Filter ℕ) (N : ℕ → ℕ) (R : ℕ → ℝ) (V : ℕ → Fin 3 → Observable) : Prop :=
  ∀ i k, ∀ᶠ t in atTop, ∀ q : ℕ → ℕ, Tendsto (fun n => (q n:ℝ)/N n) u (𝓝 t) →
    Tendsto (fun n => ‖borel (q n) (curl (R n) (V n) i k)‖) u (𝓝 0)

namespace Represents

variable [CompleteSpace P.E] [CompleteSpace H]
    {L : Ladder (layer (unitRadial J l p))}
    (hh : Heats J l p) (h : WallFilter.Action.Acts M J l p L)
    (sm : Law.Smooth M p) (hsli : Shift.Sliding C N j M) (ht : Current.BoundedTwist)
    (hn : Tendsto N u atTop) (hR : Tendsto (fun n => R n / N n) u (𝓝 1))
    (ha : 0 < a) (hU : 0 < U)
include hh h sm hsli ht hn hR ha hU

theorem pairing (hx : Represents C N j J l p a X x) (hv : Priced u N X U) (k : Fin 3) :
    ∀ᶠ t in atTop, ∃ y, Width.Reading C N j (fun n => grad (R n) (X n) k) t y ∧
      Law.Pairing J l p L t k (evolve J l p (a/t) x) y := by
  filter_upwards [eventually_gt_atTop a,eventually_gt_atTop 11] with t h₁ h₂
  fin_cases k
  · obtain ⟨y,hy,hp⟩ := Law.along_first hh h sm ha h₁ x
    exact ⟨y,Shift.read ht hn h₂ hR hU hv hsli (by decide) (hx t h₁.le) hy,hp⟩
  · obtain ⟨y,hy,hp⟩ := Law.along_second hh h sm ha h₁ x
    exact ⟨y,Shift.read ht hn h₂ hR hU hv hsli (by decide) (hx t h₁.le) hy,hp⟩
  obtain ⟨y,hy,hp⟩ := Law.along_time hh h sm ha h₁ x
  refine ⟨-y,?_,hp⟩
  exact Source.axis_gradient ht hn (Shift.self_ratio hn) one_pos (by simpa using h₂)
    hR hU hv j (fun s hs => hx s (h₁.le.trans hs)) hy

variable [u.NeBot] (hs : Levels (unitRadial J l p))
include hs
local notation "T" => unitRadial J l p

theorem gradient (hx : Represents C N j J l p a X x) (hv : Priced u N X U)
    (hy : Represents C N j J l p a (fun n => grad (R n) (X n) k) y) (d : ℝ) :
    part T d y = a⁻¹ • L.P (d-1) k (part T (d-1) x) := by
  refine Law.gradient hh hs h ha ?_ d
  filter_upwards [eventually_ge_atTop a,pairing hh h sm hsli ht hn hR ha hU hx hv k] with t hat hp
  obtain ⟨z,hz,hz'⟩ := hp
  rwa [← hz.unique (hy t hat) hn (ha.trans_le hat)]

theorem closed {V : ℕ → Fin 3 → Observable} {v : Fin 3 → H}
    (hx : ∀ i, Represents C N j J l p a (fun n => V n i) (v i))
    (hv : ∀ i, Priced u N (fun n => V n i) U) (hc : CurlZero u N R V) (d : ℝ) :
    L.Closed d (fun i => part T d (v i)) := by
  refine Law.closed hh hs h ha (fun i k => ?_) d
  filter_upwards [eventually_ge_atTop a,hc i k,pairing hh h sm hsli ht hn hR ha hU (hx k) (hv k) i,
    pairing hh h sm hsli ht hn hR ha hU (hx i) (hv i) k] with t hat ht' hp hq
  obtain ⟨z,hz,hz'⟩ := hp
  obtain ⟨w,hw,hw'⟩ := hq
  have hr := reading_sub hz hw ((hv k).mono fun _ h => grad_bounded h.1 _ _)
    ((hv i).mono fun _ h => grad_bounded h.1 _ _)
  have he := radius_limit hn (ha.trans_le hat)
  have hzw : z = w := sub_eq_zero.mp (norm_eq_zero.mp
    (tendsto_nhds_unique (hr.norm (fun z => j.norm_map z) he) (ht' _ he)))
  exact ⟨z,hz',hzw.symm ▸ hw'⟩

end Represents

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
end
