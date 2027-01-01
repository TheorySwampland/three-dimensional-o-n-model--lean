module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Separated.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Kernel.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Three separated centers give a gain beyond the seventh inverse power for the uncentered two-hole moment after subtraction of the vacuum. -/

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

set_option maxHeartbeats 800000 in
theorem result (hν : IsFreeBoundaryState betaChi ν) (hB : 1 ≤ B) (S : Shell ν B G) :
    ∃ δ₀ > (0:ℝ), ∀ δ ∈ Ioc (0:ℝ) δ₀, Target S δ := by
  obtain ⟨p,hp,J,hJ,K,hK,C,hC,hkernel⟩ := Kernel.result hν hB
  obtain ⟨D,hD,hband⟩ := Band.allow hν hB
  obtain ⟨T,hT,ht⟩ := Gap.Compact.productControl hν Current.bounded_twist
  refine ⟨min (1/30) ((p-1)/6),lt_min (by norm_num) (by linarith only [hp]),?_⟩
  intro δ hδ Q hQ
  have hd := hδ.2.trans (min_le_left ..)
  have hp' : 1+6*δ ≤ p := by linarith only [hδ.2.trans (min_le_right ..)]
  obtain ⟨e₀,he₀,hh⟩ := restore hν hB S hδ.1
  refine ⟨degree C Q,degree_one hC hQ,min e₀ (min δ (1/10^5)),
    lt_min he₀ (lt_min hδ.1 (by norm_num)),?_⟩
  intro e he β hβ P hP U hU
  obtain ⟨L,hL,N,hrestore⟩ := hh e ⟨he.1,he.2.trans (min_le_left ..)⟩
    β ⟨hβ.1,hβ.2.trans (min_le_left ..)⟩ P hP
  obtain ⟨Z,hZ,hthreshold⟩ := threshold G hδ.1
  obtain ⟨V,hV⟩ := choose hC hQ hJ hK hU hL hZ (combined T S.P.A D J K S.D L)
  obtain ⟨M₀,hM₀⟩ := eventually_atTop.mp
    (tendsto_exp_atTop.eventually_ge_atTop (max (10^8) (max (S.N:ℝ) K)))
  refine ⟨V,hV.unit,max N M₀,?_⟩
  intro F h W M a q l m hM hW hm he' hs hu hv A hA c f ω hf hdec z R hdepth hright
    hmin _ hR H hH h₀ hz u hu' v hv'
  let r := depth c/(U*A^Q)
  have hw := hV.minimum A (depth c) hA hdepth
  have hr : 10^10 ≤ r := hL.trans hw.1
  have hclose : r ≤ depth c := div_le_self (by unfold depth; positivity)
    (one_le_mul_of_one_le_of_one_le hU (one_le_rpow hA (zero_le_one.trans hQ)))
  have hsize := hM₀ F.t (((le_max_right ..).trans hM).trans hW.time)
  have hx := (le_max_right ..).trans hsize
  have htime := (le_max_left ..).trans hsize
  have hρ := smooth hW (hu.trans (he.2.trans (le_trans (min_le_right ..) (min_le_right ..))))
  have hsec : Sector F c z r := ⟨htime,hr,hρ,hclose,hright,hmin⟩
  have hl : r ≤ 4*W.L := hmin.trans hR.2
  have h₁ : β ≤ δ := hβ.2.trans (le_trans (min_le_right ..) (min_le_left ..))
  have hrr : Restored F (h ▸ S) W a l L δ r := by
    subst ν
    exact hrestore F rfl W M a q l m ((le_max_left ..).trans hM) hW hm he' hs hu hv r
      ⟨hw.1,by linarith only [hR.2,hR.1,hl]⟩
  subst ν
  have hh : Sparse F (siteAt F c) (32*A) B D f :=
    ⟨hν,one_le_exp_iff.mp (le_trans (by norm_num) htime),⟨hρ.1,hρ.2.trans (by norm_num)⟩,
      hf,hsec.thin hA hdec,by linarith only [hA],hB,hband,hD⟩
  have hc : Core F z (siteAt F c) f (32*A) B C D J K r p :=
    ⟨hsec.layout,hh,hkernel,hJ,hw.2.2.1,hK,(le_max_right ..).trans hx,hw.2.2.2,hC,hp⟩
  have hs' := stage hW hsec hc ht hT hA hH (by linarith only [hL] : 0 ≤ L)
    ⟨hδ.1,hd⟩ hp' ((le_max_left ..).trans hx) hl h₁ (hthreshold r hw.2.1)
  have hj : 0 < J := by linarith only [hJ]
  have he'' := expense_pos hT S.P.wall.pos (zero_lt_one.trans_le hD) hj (zero_lt_one.trans_le hK)
  have hcost : 0 ≤ combined T S.P.A D J K S.D L := by
    have := S.separate.pos
    have := S.P.wall.pos
    have : 0 < L := by linarith only [hL]
    unfold combined
    positivity
  exact (read_stage hs' hrr hdec h₀ hz hu' hv').trans (convert_bound hA hQ hU
    (show 0 < depth c by unfold depth; positivity) hd hcost hV.charge)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated
end
