module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Dose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Kernel.Joint.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Price.Late
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two transfers and the compact core have separately calibrated
powers. All three gains are fixed before choosing the desired excess. -/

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

structure Rule (S : Shell ν B G) where
  b : ℝ
  opening : Opening S b
  C : ℝ
  cost : 1 ≤ C
  allow : Allow ν B C
  U : ℝ
  rate : Price.Rate U
  t : ℝ
  K : ℝ
  W : ℝ
  t_pos : 1 < t
  K_pos : 1 ≤ K
  W_pos : 1 ≤ W
  passage : Passage ν t K W
  s : ℝ
  L : ℝ
  N : ℝ
  s_pos : 1 < s
  L_pos : 1 ≤ L
  N_pos : 1 ≤ N
  outer : Outer.Estimate ν s L N
  r : ℝ
  J : ℝ
  T : ℝ
  E : ℝ
  r_pos : 1 < r
  J_pos : 1 ≤ J
  T_pos : 1 ≤ T
  E_pos : 1 ≤ E
  joint : Kernel.Joint.Target ν B r J T E

theorem rule (hν : IsFreeBoundaryState betaChi ν) (hb : 1 ≤ B)
    (S : Shell ν B G) : Nonempty (Rule S) := by
  obtain ⟨b,hb'⟩ := opening S
  obtain ⟨C,hC,hc⟩ := Band.allow hν hb
  obtain ⟨U,hu⟩ := Price.rate
  obtain ⟨t,ht,K,hK,W,hW,hg⟩ := passage hν
  obtain ⟨s,hs,L,hL,N,hN,ho⟩ := Source.Tail.outer hν
  obtain ⟨r,hr,J,hJ,T,hT,E,hE,hj⟩ := Kernel.Joint.result hν hb
  exact ⟨⟨b,hb',C,hC,hc,U,hu,t,K,W,ht.1,hK,hW,hg,s,L,N,hs.1,hL,hL.trans hN,ho,
    r,J,T,E,hr,by linarith only [hJ],hT,hE,hj⟩⟩

def power (ε : ℝ) := 1+72*ε

structure Excess {S : Shell ν B G} (h : Rule S) (ε : ℝ) : Prop where
  small : ε ∈ Ioc (0:ℝ) (1/1000)
  outer : power ε ≤ h.s
  transfer : power ε ≤ h.t
  core : power ε ≤ h.r

theorem Rule.excess {S : Shell ν B G} (h : Rule S) :
    ∃ δ₀ > (0:ℝ), ∀ δ ∈ Ioc (0:ℝ) δ₀, Excess h (δ/8) := by
  let u := min (1/1000) (min ((h.s-1)/9) (min ((h.t-1)/9) ((h.r-1)/9)))
  have hs := sub_pos.mpr h.s_pos
  have ht := sub_pos.mpr h.t_pos
  have hr := sub_pos.mpr h.r_pos
  refine ⟨u,by unfold u; positivity,fun δ hδ => ?_⟩
  have he := hδ.2.trans (min_le_left ..)
  have hv := hδ.2.trans (min_le_right ..)
  have hw := hv.trans (min_le_right ..)
  refine ⟨⟨div_pos hδ.1 (by norm_num),by linarith only [he]⟩,?_,?_,?_⟩
  · unfold power
    linarith only [hv.trans (min_le_left ..)]
  · unfold power
    linarith only [hw.trans (min_le_left ..)]
  unfold power
  linarith only [hw.trans (min_le_right ..)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
