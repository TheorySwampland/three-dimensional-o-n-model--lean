module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Sparse.Total
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use one calibration hypothesis to control both pieces of the centered reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource dyadicCost)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile (Primitive)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (coefficient)
open Asymmetric (Decay vacuum)

namespace Distance

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ}
    {S : Shell F.ν B g} {W : Window} {c : Point 2}
    {A D R X L t p ε δ β : ℝ} {J : Site → ℝ} {i : Fin 3}


variable {ν : Construction.Mesh.Grid.Law} {η U j N T C₀ K₀ : ℝ}

structure Driver (F : Frame) {B : ℝ} {g : Primitive.Control} (S : Shell F.ν B g) (W : Window)
    (M a q p D l b U η T K L j K₀ C₀ : ℝ) : Prop where
  stage : Fee.Stage F S W M a q p D l b U η
  plan : Sparse.Plan S b U η T K
  growth : Sparse.Growth S L
  cost : 0 ≤ L
  kernel : Kernel.Remote.Target F.ν B j K₀ C₀
  start : K₀ ≤ exp F.t
  rate : η ≤ S.η
  price : 1 ≤ C₀
  base : 1 ≤ K₀
  gain : 8*S.η ≤ j
  low : 8*S.η ≤ 1/4

def anchor (S : Shell ν B g) (U K L K₀ C₀ A : ℝ) :=
  10^20 * 4 * Sparse.fee S U K L * (K₀*A^C₀)

variable (m : Driver F S W M a q p D l b U η T K L j K₀ C₀)
    (y : Field F W ω c a H β)

include m y

theorem inner (e : Sparse.Flat F S c f A R) (hb : β ≤ S.η)
    (hn : K₀*A^C₀ ≤ R)
    (hc : depth c ≤ W.L) (hD : depth c = 10^4*R)
    (hr : W.a ≤ r) (hd : S.W*r ≤ R)
    (hj : Suitable F 1 c J) (i : Fin 3) :
    |∑ z ∈ box (F.extent W.L), F.ringMoment (Near.cap F W r J) i z *
        Sparse.rawPair F W f ω z| ≤
      anchor S U K L K₀ C₀ A * H^2 * a^2 * (depth c)^(-3-β) := by
  obtain ⟨hv,hm⟩ := y.near hD hc e.one
  have h₀ : r ≤ R := by
    have hi := Near.depth_scale m.stage.toPacket
    have hp := pos_of_mul_pos_left ((by norm_num : (0:ℝ)<128).trans_le hi) (exp_pos _).le
    linarith only [mul_le_mul_of_nonneg_right S.wide.2 (hp.le.trans hr),hd,hp,hr]
  have h₁ : R ≤ exp (g.c*M) := by
    have hx := mul_nonneg g.rate.le m.stage.depth
    linarith only [hD,hc,e.one,m.stage.large,exp_le_exp.mpr
      (by linarith only [hx] : g.c*M/4 ≤ g.c*M)]
  have hs := Sparse.total m.stage m.plan e m.rate hr
    (by linarith only [h₀,hD,hc,e.one]) h₁ hd m.growth m.cost hv hm m.kernel
    m.base m.price hn m.start m.gain m.low hj i

  have ht := inner_power e.one hD y.small (mul_le_mul_of_nonneg_left hb (by norm_num))
  have hp := Sparse.fee_nonneg (U := U) (K := K) S m.cost
  have hk := m.base
  have ha := e.size
  have hu := mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ Sparse.fee S U K L * 4*H^2*a^2*(K₀*A^C₀))
  exact hs.trans (le_trans (le_of_eq (by ring)) (hu.trans_eq (by unfold anchor; ring)))

theorem outer (hf : PositiveSource f B) (hs : Decay S.σ A c f)
    (e : Costs F W a B S.σ δ ε A t X)
    (hc : depth c ≤ W.L) (hx : X ≤ depth c)
    (hβ : 2*β ≤ δ) (he : 4*β ≤ ε)
    (hr : depth c/(2*t) ≤ r) (hJ : Suitable F 1 c J) (i : Fin 3) :
    |∑ z ∈ box (F.extent W.L), J z * coefficient F W.a W.L i z * rest F W f ω z r| ≤
      charge β (gross X t * a^2 * H^2) * depth c ^ (-3-β) := by
  have hj : ∀ z, |J z| ≤ 1 :=
    fun z => hJ.elim (fun k => k.bound z) (fun k => (k z).trans (min_le_left ..))
  have hw := zero_lt_one.trans_le (m.stage.test.trans m.stage.edge)
  refine total (m.stage.depth.trans m.stage.time) hw hj hr y.small.1 hβ he e.large e.range ?_ i
  intro z hz
  obtain ⟨hH,h₀,h₁⟩ := y.stage hz
  have h₃ := m.stage.fixed.ready
  have h₄ := m.stage.primitive.reading 1
    ⟨exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg g.rate.le m.stage.depth)),
      one_le_exp (mul_nonneg g.rate.le m.stage.depth)⟩
  exact e.apply S.P.free h₃.smooth h₄.bounded hf hs hx hc hz m.stage.inner hH h₀ h₁

end Distance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
