module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Sum.Surface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Testing the primitive divergence requires one wall estimate at each
active gate site, including sites beyond the support of the source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift_sub)
open Selection.Observation.Estimate.Discrete (Raw)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Insertion (point_bounded)

variable {ν : State} {g : Gauge F.ν B} {c : Costs F.ν}
    {U : Raw} {z : Site} {d b e A : ℝ} {X Y : Observable}

open Rigid.Special.Source.Insertion (mean_smul mean_sub mean_add Density)
open Rigid.Special.Source.Lattice (siteAt site_measurable cell_change)
variable {Z : Observable} {ι : Type} {S T : Point 2 → Observable}

open Selection.Speed (spacing)
open Construction.Displacement (step)
open QFTInfra.LatticeMaximalCorrelation renaming shift → translateMark

variable {I : Finset Site} {j : Fin 3} {w : Site} {χ : Site → ℝ}

open Selection.Observation.Estimate.Discrete (diff vector tensor)
open Rigid.Special.WallFilter (grad)
open Rigid.Special.WallFilter.Lattice (pair pair_sum diff_support)
open QFTInfra.LatticeMaximalCorrelation (shift_sum shift_smul)
variable {n : ℕ} {σ : SpinConfiguration 2}

open Insertion (Pricing)
variable {P : Pricing F.ν B} {N J : ℝ}

structure Reader (F : Frame) (f : Point 2 → ℝ) (χ : Site → ℝ) (X : Observable)
    (d N : ℝ) : Prop extends Test F f X where
  nonneg : 0 ≤ N
  gate : ∀ z, |χ z| ≤ 1
  pay : ∀ z, χ z ≠ 0 → ∀ {Y : Observable} {A : ℝ},
    Paid (F.region z d) (F.site f) Y A → |read F f X Y| ≤ N*A

theorem Reader.observer (h : Reader F f χ X d N) (hg : Gate F f u I χ) :
    Observer F f X u d N := by
  refine ⟨h.toTest,h.nonneg,?_⟩
  rintro z ⟨x,hx,he⟩
  exact h.pay z (by rw [hg.active x hx z he]; exact one_ne_zero)

theorem Test.unmarked (h : Test F f 1) (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : 0 < F.ρ) (hf : PositiveSource f B) (d L : ℝ) :
    Reader F f (outer F L) 1 d 1 := by
  refine ⟨h,zero_le_one,fun z => ?_,fun z _ Y A hp => ?_⟩
  · rw [outer,abs_of_nonneg (cut_mem _ _).1]
    exact (cut_mem ..).2
  rw [read,mul_one,one_mul]
  exact Frame.paid_mean hν hρ hf.toCompactSource hf.nonneg hp

theorem Test.inner (h : Test F f X) (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hf : PositiveSource f B) (hs : Shield.Separation K n) (hk : 0 ≤ K)
    (hn : (n:ℝ) ≤ d*exp F.t) (hl : 1 ≤ d*exp F.t)
    (hr : 0 < r) (hr' : r ≤ L) (hd : 10000000*d ≤ r)
    (hp : Paid (F.region 0 d) (F.site f) X A) :
    Reader F f (outer F L - outer F r) X d ((K+1)*A) := by
  refine ⟨h,mul_nonneg (by positivity) hp.nonneg,fun z => ?_,fun z hz Y M hy => ?_⟩
  · rw [Pi.sub_apply,outer,outer]
    obtain ⟨h₁,h₂⟩ := cut_mem L (F.position z)
    obtain ⟨h₃,h₄⟩ := cut_mem r (F.position z)
    exact abs_le.mpr ⟨by linarith only [h₁,h₄],by linarith only [h₂,h₃]⟩
  have hm : r ≤ ‖F.position z‖ := by
    refine le_of_not_gt fun ht => hz ?_
    rw [Pi.sub_apply,outer,outer,cut_one (hr.trans_le hr') (ht.le.trans hr'),
      cut_one hr ht.le,sub_self]
  rw [read,mul_comm Y X]
  exact (Frame.pairing hν hρ hf.toCompactSource hf.nonneg hs hn hl (hd.trans hm)).joint hp hy

theorem paid_vector (h : Count.Prepared (exp F.t) u J e F.A F.defect)
    (hr : F.Ready P u) (hf : PositiveSource f B) (j : Fin 3) (w : Site) :
    Paid (F.region w u) (F.site f) (coveredSite F u f (F.defect j) w) (P.A*e) := by
  have he := (Rigid.Special.WallFilter.prediction_le_m _ _ j).trans h.error
  obtain ⟨_,hp⟩ := (hr.segment le_rfl le_rfl hr.small).fits le_rfl w (h.vector j).bounded
    (h.inner_vector j)
  exact (hp.paid_terminal hr hf).mono (mul_le_mul_of_nonneg_left he P.wall.pos.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
