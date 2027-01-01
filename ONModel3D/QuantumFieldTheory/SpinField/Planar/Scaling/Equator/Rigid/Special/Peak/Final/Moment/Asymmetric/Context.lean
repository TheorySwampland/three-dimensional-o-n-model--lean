module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Chart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A late visit settles all state-dependent lower bounds before
the source or either of its observation points is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Source.Cloud (leg)
open Source.Insertion (cov)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}

open Source.Tail
open Equator.Quiet.Profile.Price (Paid)
variable {X Y Z : Observable} {t k s J L P : ℝ}
    {n i j : ℕ}

open Source.Tail.Outer (field hole index region blank_commute)
open Source.Tail.Center (extra signal)
variable {W : ℝ}

open Moment.Unit (frame pull)
open Source.Tail.Band (Allow)
variable {U T : ℝ}

variable {V : ℝ}

open Gap.Infinity (reduced reduced_bounded pairing_average mean_average shift_scalar)
variable {I O b r : ℝ} {g₀ : Point 2 → ℝ}

open Source.Lattice (siteAt)
open Source.Tail.Band (Guard fits)
open Equator.Quiet.Profile.Insertion (cut cut_one cut_zero cut_mem)
open QFTInfra.LatticeMaximalCorrelation (shift_zero)
variable {f₀ : Point 2 → ℝ} {α β δ₀ η θ : ℝ}

open Fee (masked)
open Source.Reference (scalar)
open Source.Tail.Remove (Watch Observer Charged)
variable {S : Shell F.ν B G} {ε δ' p' r₀ N Q : ℝ}

variable {h : Rule S}

structure Context (F : Frame) {B : ℝ} {G : Primitive.Control} {S : Shell F.ν B G}
    (h : Rule S) (w : Window) (M a q p D l ε A β C K : ℝ) : Prop
    extends Fee.Stage F S w M a q p D l h.b h.C ε where
  limit : Limit h ε A β
  law : h.T ≤ exp F.t
  box : h.W ≤ exp F.t
  mesh : h.N ≤ exp F.t
  fee : β^11 ≤ K*A^C
  spaceW : 10^12*h.W*β ≤ K*A^C
  spaceN : 10^12*h.N*β ≤ K*A^C
  distance : 10^16*β ≤ K*A^C

namespace Context
variable (x : Context F h w M a q p D l ε A β C K)
include x

theorem cover {Z : ℝ} (hz : 0 ≤ Z) (he : Z*β ≤ K*A^C)
    (hr : K*A^C*depth c ≤ R) : Z*max β (depth c) ≤ R := by
  have hc : 1 ≤ depth c := le_add_of_nonneg_right (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left (max_le (le_mul_of_one_le_right x.limit.pos.le hc)
    (le_mul_of_one_le_left (zero_le_one.trans hc) x.limit.unit)) hz).trans
      ((mul_assoc ..).ge.trans ((mul_le_mul_of_nonneg_right he (zero_le_one.trans hc)).trans hr))

theorem chart (hf : PositiveSource f B) (hg : Decay S.σ A c f)
    (hz : ‖F.position z‖ ∈ Icc (K*A^C*depth c) (6*w.L)) (hH : 1 ≤ H)
    (h₀ : |F.correction 1 0 ω| ≤ H*a) (h₁ : |F.correction 1 z ω| ≤ H*a)
    (hu : u ∈ Icc l w.u) (hv : v ∈ Icc l w.u) :
    Chart F h w M a q p D l ε f ω z c A β (max β (depth c)) ‖F.position z‖ H u v := by
  have hp : 0 < unitSize (max β (depth c)) := by
    unfold unitSize
    have := x.limit.pos
    positivity
  have ht := zero_lt_one.trans_le h.W_pos
  have hn := zero_lt_one.trans_le h.N_pos
  refine ⟨x.toStage,x.limit,hf,hg,rfl,x.law,x.box,x.mesh,?_,?_,
    x.cover (by norm_num) x.distance hz.1,rfl,hz.2,hH,h₀,h₁,hu,hv⟩
  · rw [le_div_iff₀ hp,unitSize,mul_left_comm,← mul_assoc]
    exact x.cover (by positivity) x.spaceW hz.1
  rw [le_div_iff₀ hp,unitSize,mul_left_comm,← mul_assoc]
  exact x.cover (by positivity) x.spaceN hz.1

end Context

def Valid {S : Shell ν B G} (_h : Rule S) (ε C K e N : ℝ) :=
  ∀ (F : Frame) (hF : ν = F.ν) {w M a q p D l}, p ∈ Ioc (0:ℝ) e → N ≤ M →
    Packet F (hF ▸ S) w M a q p D l → w.u ≤ e →
    ∀ A ≥ (1:ℝ), ∃ β, ∃ j : Rule (hF ▸ S), Context F j w M a q p D l ε A β C K

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
