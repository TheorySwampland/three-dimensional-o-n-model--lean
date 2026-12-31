module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Endpoints
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Clip
import Mathlib.Tactic.Positivity

/-! Clip a local reading before looking at the outer report.
This uses the higher moment only at the input layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Filter Finset MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical Topology

open Joining.Transport renaming reading → readAt
open Joining.Transport (reading_poster reading_diff expand_reading table_image)
open UniqueCFT.Report (Law)
open Meet.Taylor (table)
open Tier (Slim lo)

variable {A B : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {p : Letters A} {q : Letters B} {hp : ∀ S x, 0 < entries p S x}
    {hq : ∀ S y, 0 < entries q S y} {V : Hilbert p} {Y : Hilbert q}
    {m n N R k : ℕ} {d D c C M ε ρ : ℝ}

def clipped (hp : ∀ S x, 0 < entries p S x) (m : ℕ) (M : ℝ) (V : Hilbert p) :=
  Spin.cut M ∘ readAt hp m V

def clipLoss (d D M : ℝ) (m : ℕ) :=
  D*(1-exp (-d))⁻¹*exp (-(d*m)) + D^2/M

theorem clip_error (hp : ∀ S x, 0 < entries p S x) (hd : 0 < d)
    (hk : 2 ≤ k) (hM : 0 < M) (hv : Slim hp (2*k) d D V) (m : ℕ) :
    NormLE p k (clipLoss d D M m)
      (V - (Hilbert.tests p).expand (box m) (clipped hp m M V)) := by
  have hk' : 0 < k := by omega
  have hu := (slim_lower hv (by omega) (by omega : k ≤ 2*k)).tail hk hd m
  refine NormLE.chain hu ?_ hk'
  rw [← expand_reading,(Hilbert.tests p).expand_sub]
  refine ⟨Carrier.Transport.expand_memLp ..,?_⟩
  have ha := Spin.cut_moment (p := p) hM (readAt hp m V) hk' 1
  rw [pow_one,expand_reading] at ha
  exact ha.trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ lpNorm_nonneg (lp_localize hp (by omega) (box m) hv.whole).2 2) hM.le)

variable {X : Type} [Fintype X] {P : Law (Word X N)} {b : X → B}
    {u : Word X N → Word A R}

open Meet.Restart.Layer (translate)
variable {hh : Homogeneous p} {z : Site}

theorem pull_clip (hi : Image P (table p hp (box R)) u) (hd : 0 < d)
    (hk : 2 ≤ k) (hM : 0 < M) (hv : Slim hp (2*k) d D V) (hm : StatisticalMechanics.move z (box m) ⊆ box R) :
    Moment P k (clipLoss d D M m) (fun x => readAt hp R (translate hh z V) (u x) -
      clipped hp m M V (crop hm (u x))) := by
  have hu := (clip_error hp hd hk hM hv m).shift hh z
  rw [map_sub,← expand_crop hh hm] at hu
  have ht := reading_diff hp R (by omega : 0 < k) hu
  simp only [readAt,(Hilbert.sample p hp).average_expand
    (show box R ⊆ box R from le_rfl)] at ht
  exact (hi.moment _).mpr ht

theorem Endpoints.whole (h : Endpoints hp hq V Y c C z) (hk : 0 < k) (hv : NormLE p k D V) :
    NormLE q k D Y := by
  refine limit_moment (lpNorm_nonneg.trans hv.2) (full_localize hq Y) (.of_forall fun N => ?_)
  obtain ⟨X,_,R,P,b,u,h⟩ := h N
  have ht : Moment (table p hp (box R)) k D (readAt hp R V) := by
    apply NormLE.word _ hk hp
    rw [expand_reading]
    exact lp_localize hp hk _ hv
  change NormLE q k D (lo hq N Y)
  rw [← expand_reading hq N Y,funext h.posterior]
  exact (h.output.post ((h.input.moment _).mpr ht) hk).expand hk


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
