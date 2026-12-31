module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag.Selected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Spatial
import Mathlib.Tactic.Positivity

/-! Reserve the low inverse, the activity exponent and
the spatial array estimates before choosing a stationary
letter table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean

open Filter
open scoped Topology


open scoped Classical ENNReal
open Network Network.Flow
open Network.Flow.Slot (Mass Local)

open Stress.Fixed.Construction.Mesh.Root (embed)
variable {κ : Type} {F : Frame κ} {u v r : ℝ} {η θ : Wide} {X : Finset Site}

open scoped Classical
open ContinuousLinearMap (fst snd)
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}

variable {C K : ℝ}

open Network.Eliminate (low)
open Calibration.High (Supply)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (X₀ : Supply κ Q Δ p d u η)

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration.Bundle (Sheet)
open Network.Flow.Slot (scale)
open Lag (Collar)

variable {M a β m w : ℕ} {H δ q P D : ℝ}

local notation "E" => Mass X₀.F u
local notation "L" => low Q Δ p
local notation "B" => X₀.F.ratio.val

structure BlockDepth (w : Collar X₀.F u r (r*δ/10) a) (M m n : ℕ) (C P D : ℝ) : Prop where
  width_eq : (width m:ℝ) = B^(a+n)
  one : 1 ≤ P
  budget : Budget M (P+1) (B^(a+n)) D d
  data : ∀ J : L →L[ℝ] E, (∀ x, X₀.m.Q (J x) = x) → ‖J‖ ≤ C →
    ∃ z : Data (Sheet Site E) (Sheet Site L), z.Bounds P (B^(a+n)) D d ∧
      z.J = Bundle.repeatAlong id J ∧ (∀ j, z.A j = Bundle.forward w X₀.m m n) ∧
      Sustains z (Bundle.flat Site E) (Bundle.flat Site L)

theorem depths (hd : (M:ℝ)+4 < d) (hβ : X₀.F.period = width β)
    (z : Collar X₀.F u r (r*δ/10) a) (hC : 1 ≤ C) :
    ∃ P D, ∀ᶠ n in atTop, BlockDepth X₀ z M (level X₀ β (a+n)) n C P D := by
  obtain ⟨R,D,hR,hg,he⟩ := Lag.depths (m := X₀.m) z X₀.large X₀.radius hd
    (zero_le_one.trans hC) (Module.finrank ℝ L)
  refine ⟨R^2,D,?_⟩
  have ht : Tendsto (fun n : ℕ => a+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n a) tendsto_id
  filter_upwards [ht.eventually he,eventually_gt_atTop 0] with n hh hn
  have hw := level_eq X₀ (n := a+n) hβ (by omega)
  refine ⟨hw,one_le_pow₀ hR,hh.1,fun J hj hb => ?_⟩
  obtain ⟨c,hj',hc⟩ := Acceleration.array X₀ hw z.shift hj hC hb
  have hs (x : L) : X₀.m.Q (z.step X₀.m (level X₀ β (a+n)) (a+n-a) (X₀.m.S x)) =
      X₀.m.Q (c.step (a+n) (X₀.m.S x)) := by
    rw [Nat.add_sub_cancel_left,hc,z.projected (model X₀) (by omega)]
  obtain ⟨t,ht',htq,_,hta⟩ := hh.2 _ c hs
  simp only [Nat.add_sub_cancel_left] at hta
  obtain ⟨v,hv,hj'',ha,hm⟩ := Bundle.spatial_flat z t hR hg hh.1.pos
    (high_power (zero_lt_one.trans X₀.large) X₀.radius (a+n)) hta htq
  exact ⟨v,hv,by rw [hj'',ht',hj'],ha,hm⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean
end
