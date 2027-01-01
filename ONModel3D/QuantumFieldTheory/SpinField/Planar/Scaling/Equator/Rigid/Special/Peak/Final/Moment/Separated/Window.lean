module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Separated.Parameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the width threshold after the comparison constants. A single power of the amplitude pays for the minimum width, the initial radius and the core transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated

open Filter Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Tail
open Price (Hole Paid)

variable {F : Frame} {X Y : Observable} {f g : Point 2 → ℝ}
    {z j : Site} {A B C D J K L M P R k u v w : ℝ}
open Stress.Fixed.Construction
open Gap.Infinity (reduced)
open Source.Tail.Outer (hole index)
variable {r : ℝ} {ν : Mesh.Grid.Law}
variable {a p α δ t E T U V H : ℝ}
open Asymmetric (vacuum)
open Source.Expansion renaming raw → rawValue
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Tail.Remove (Observer Watch)
open Source.Lattice (siteAt)
open Asymmetric (Decay)
variable {G : Primitive.Control} {S : Shell F.ν B G} {l q m σ : ℝ}
    {ω : Point 2 → ℝ} {c : Point 2}

variable {Q : ℝ}

structure Choice (C D J K L Q T U V : ℝ) : Prop where
  unit : 1 ≤ T
  charge : V*32^(C+2)*U^(8:ℝ) ≤ T
  minimum : ∀ A R, 1 ≤ A → T*A^(degree C Q) ≤ R →
    L ≤ R/(U*A^Q) ∧ D ≤ R/(U*A^Q) ∧
    32*A ≤ R/(U*A^Q)/J ∧ K*(32*A)^C ≤ R/(U*A^Q)

theorem choose (hC : 1 ≤ C) (hQ : 1 ≤ Q) (hJ : 10^6 ≤ J) (hK : 1 ≤ K)
    (hU : 1 ≤ U) (_hL : 10^10 ≤ L) (_hD : 0 ≤ D) (V : ℝ) :
    ∃ T, Choice C D J K L Q T U V := by
  let W := max L (max D (max J K))
  have hl : L ≤ W := le_max_left ..
  have hd : D ≤ W := le_max_of_le_right (le_max_left ..)
  have hj : J ≤ W := le_max_of_le_right (le_max_of_le_right (le_max_left ..))
  have hk : K ≤ W := le_max_of_le_right (le_max_of_le_right (le_max_right ..))
  let T := max 1 (max (V*32^(C+2)*U^(8:ℝ)) (W*32^C*U))
  have ht : W*32^C*U ≤ T := le_max_of_le_right (le_max_right ..)
  refine ⟨T,le_max_left ..,le_max_of_le_right (le_max_left ..),fun A R ha hr => ?_⟩
  have hw : 0 ≤ W := zero_le_one.trans (hK.trans hk)
  have he := common ha hC hQ hU hw ht hr
  have ha' : 1 ≤ 32*A := by linarith only [ha]
  have hb : 32*A ≤ (32*A)^C := (rpow_one _).symm.le.trans
    (rpow_le_rpow_of_exponent_le ha' hC)
  have hu := (le_mul_of_one_le_right hw (ha'.trans hb)).trans he
  refine ⟨hl.trans hu,hd.trans hu,?_,(mul_le_mul_of_nonneg_right hk (zero_le_one.trans
    (ha'.trans hb))).trans he⟩
  rw [le_div_iff₀ (by linarith only [hJ] : 0 < J),mul_comm]
  exact (mul_le_mul hj hb (zero_le_one.trans ha') hw).trans he

theorem smooth {W : Source.Lattice.Window}
    (h : Packet F S W M a q p D l) (he : W.u ≤ 1/10^5) :
    F.ρ ∈ Ioc (0:ℝ) (1/10^10) := by
  obtain ⟨_,hp,_⟩ := h.common
  refine ⟨hp.ready.smooth,?_⟩
  rw [h.smooth]
  exact (pow_le_pow_left₀ (exp_pos _ |>.le.trans h.range)
    (h.aperture.trans (h.inner.trans he)) 2).trans (by norm_num)

theorem threshold (G : Primitive.Control) (hδ : 0 < δ) :
    ∃ D ≥ (0:ℝ), ∀ r ≥ D, G.cost*10^33 ≤ r^δ := by
  obtain ⟨D,hD⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hδ).eventually_ge_atTop (G.cost*10^33))
  exact ⟨max 0 D,le_max_left ..,fun r hr => hD r ((le_max_right ..).trans hr)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated
end
