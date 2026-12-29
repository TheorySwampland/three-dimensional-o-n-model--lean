module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Angle
public import UniqueCFT.Geometry.Cone.Angular.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Height
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The double cones over one tip read a heated local vector with a fixed
arcsine mean. The angular mean of the caps is known from the wedges and from
the charge, and the four-corner law moves it to the vertical double cones. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Geometry UniqueCFT.Geometry.Wedge UniqueCFT.Cap
open UniqueCFT.Geometry.Sector UniqueCFT.Entropy.Sector
open UniqueCFT.Geometry.Cone (tilted vertical mean HasCap AngularComparison CapSide)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open Vacuum (network)
open Filter Set MeasureTheory
open scoped Topology Real

local notation "turn" => UniqueCFT.Geometry.Cone.turn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {x : E} {t b a ε : ℝ} {F : Profile}

theorem height_eq (h : UniqueCFT.Entropy.Sector.Admits G x F) :
    height (network G) x F = reading G x F := form_of_regular h

theorem vertical_monotone (ht : 0 < t)
    (hv : ∀ a, t ≤ a → UniqueCFT.Entropy.Sector.Admits G x (vertical a)) :
    MonotoneOn (fun a => reading G x (vertical a)) (Ici t) := by
  intro u hu v hv' huv
  refine (hv v hv').anti (hv u hu) ?_
  intro y
  exact div_le_div_of_nonneg_left (by positivity) (ht.trans_le hu) huv

/-- The vertical double cones are exhausted from within. -/
theorem vertical_continuous (ht : 0 < t)
    (hv : ∀ a, t ≤ a → UniqueCFT.Entropy.Sector.Admits G x (vertical a)) {a : ℝ} (ha : t ≤ a) :
    ContinuousWithinAt (fun u => reading G x (vertical u)) (Icc t a) a := by
  have hp := ht.trans_le ha
  have hm : ∀ᶠ u in 𝓝[Icc t a] a, u ∈ Icc t a := eventually_mem_nhdsWithin
  refine (hv a ha).reading_limit (hv t le_rfl) (hm.mono fun u hu y => ?_)
    (hm.mono fun u hu y => ?_) ?_
  · exact div_le_div_of_nonneg_left (by positivity) (ht.trans_le hu.1) hu.2
  · exact div_le_div_of_nonneg_left (by positivity) ht hu.1
  · intro p hp'
    obtain ⟨d,hd,h⟩ := cone_scale_exhaust hp'
    refine ⟨_, h, ?_⟩
    have hl : a/(1+d) < a := div_lt_self hp (by linarith)
    filter_upwards [hm, nhdsWithin_le_nhds (lt_mem_nhds hl)] with u hu hu' y
    change (1+y^2)/u ≤ (1+d) * ((1+y^2)/a)
    have hu₀ := ht.trans_le hu.1
    rw [div_lt_iff₀ (by linarith)] at hu'
    rw [← mul_div_assoc, div_le_div_iff₀ hu₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hu'.le (by positivity : (0:ℝ) ≤ 1+y^2)]

/-- The angular comparison of all vertical double cones over one tip. -/
theorem angular (hch : Chart (network G)) (hk : Constants (network G) x) (ht : 0 < t)
    (hv : ∀ a, t ≤ a → UniqueCFT.Entropy.Sector.Admits G x (vertical a))
    (hc : ∀ θ, UniqueCFT.Entropy.Sector.Admits G x (tilted 0 t θ))
    (hi : Integrable (fun θ => reading G x (tilted 0 t θ)) turn)
    (he : mean (fun θ => reading G x (tilted 0 t θ)) = b) :
    AngularComparison (fun a => reading G x (vertical a)) t b
      (fun ε θ => height (network G) x (tilted ε t θ)) := by
  have hq := hv t le_rfl
  have hh {ε : ℝ} (hε : ε ∈ Icc (0:ℝ) 1) (θ : ℝ) :
      height (network G) x (tilted ε t θ) = reading G x (tilted ε t θ) :=
    height_eq (admits_tilted ht hq hc hε θ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨C,hC,hl,hb⟩ := capSide_of_mean ht hq hc hi he
    refine ⟨C, hC, hl.mono fun θ h => h.congr' ?_, hb⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one (α := ℝ)))]
      with ε hε hε'
    exact (hh ⟨(mem_Ioi.mp hε).le, hε'.le⟩ θ).symm
  · filter_upwards with θ
    intro ε hε δ hδ hle
    dsimp only
    rw [hh (Ioc_subset_Icc_self hε), hh (Ioc_subset_Icc_self hδ)]
    exact (admits_tilted ht hq hc (Ioc_subset_Icc_self hε) θ).anti
      (admits_tilted ht hq hc (Ioc_subset_Icc_self hδ) θ) (tilted_mono ht θ hle)
  · intro ε hε
    rw [show (fun θ => height (network G) x (tilted ε t θ)) =
      fun θ => reading G x (tilted ε t θ) from funext (hh (Ioc_subset_Icc_self hε))]
    exact tilted_measurable ht hq hc hε
  · intro ε hε
    have hval := hch.valuation hk
    refine Transfer.profile_pair ht hε hval ?_ (fun a ha => height_eq (hv a ha))
    intro Q hd
    obtain ⟨a,z,c,hb,hc',rfl⟩ := hd.form
    have hend : Admits (network G) x (vertical t) := ⟨Vacuum.standard_space hq.standardAt,
      finite_of_regular hq⟩
    exact hch.clipped hval hc' hb (hch.between (hk c hc') hend (Fits.roof hb c z).lower hd.upper)
      (hk c hc')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
