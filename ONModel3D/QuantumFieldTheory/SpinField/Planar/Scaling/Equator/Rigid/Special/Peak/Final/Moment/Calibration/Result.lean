module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two endpoint changes obey a common summable estimate on every sufficiently deep window. The two aperture sizes are chosen independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Asymmetric (Decay vacuum)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}
open Source.Cloud (leg)
open Source.Insertion (cov)
variable {r T U V X L : ℝ}
open Equator.Quiet.Profile.Price (Paid)
variable {b W k n : ℝ} {S : Shell F.ν B G}

open Filter

theorem result (hν : IsFreeBoundaryState betaChi ν) (hB : 1 ≤ B) (S : Shell ν B G)
    (hδ : δ ∈ Ioc (0:ℝ) (1/100)) (ha : Asymmetric.Target S δ) : Target S δ := by
  obtain ⟨C,hC,e₀,he₀,hfar⟩ := ha
  obtain ⟨b,hb⟩ := opening S
  obtain ⟨U,hU,hband⟩ := Source.Tail.Band.allow hν hB
  obtain ⟨T,hT,ht⟩ := Asymmetric.local_cost S hb.unit.1
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hδ.1).eventually_ge_atTop (G.cost*10^33))
  let W := max (10^10) Z
  have hw : 10^10 ≤ W := le_max_left ..
  have hg : ∀ r ≥ W, G.cost*10^33 ≤ r^δ := fun r hr => hZ r ((le_max_right ..).trans hr)
  obtain ⟨N,hN⟩ := Fee.late S hb.unit.1 hband hB hb hU
    ⟨hδ.1,hδ.2.trans (by norm_num)⟩ 0
  refine ⟨4+2*C,by linarith only [hC],min e₀ (min b δ),lt_min he₀
    (lt_min hb.unit.1 hδ.1),?_⟩
  intro e he p hp D hD
  obtain ⟨K,hK,L,hL⟩ := hfar e ⟨he.1,he.2.trans (min_le_left ..)⟩
    p ⟨hp.1,hp.2.trans (min_le_left ..)⟩ D hD
  have hf : 1 ≤ fee S b U δ T W*K^2 :=
    one_le_mul_of_one_le_of_one_le (le_max_left ..) (one_le_pow₀ hK)
  refine ⟨16*(fee S b U δ T W*K^2),by linarith only [hf],max N L,?_⟩
  intro F h w M a q l m hM hW hm he' hs hu hu' A hA c f ω hsource hd z k d hk H hH h₀ hz u h₁ v h₂
  subst ν
  have hlow := hu.trans (he.2.trans (le_trans (min_le_right ..) (min_le_left ..)))
  have hrate := hp.2.trans (le_trans (min_le_right ..) (min_le_right ..))
  have hstage := (hN F rfl ((le_max_left ..).trans hM) hW hlow hrate).1
  have hfar' : Far F w B S.σ K C δ a l :=
    hL F rfl w M a q l m ((le_max_right ..).trans hM) hW hm he' hs hu hu'
  have haxis := axis hstage hT ht hw hg hK hC hδ hfar'
  have hX := (hW.primitive.at_one G.rate.le hW.depth).1.bounded
  exact both hν hstage.fine.1 hX haxis hA hsource hd hk hH h₀ hz h₁ h₂ hf hδ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration
end
