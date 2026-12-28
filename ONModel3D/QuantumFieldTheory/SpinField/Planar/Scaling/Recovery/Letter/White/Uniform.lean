module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.White.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Far
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Scale

/-! # Uniformly small loss at a fixed subcell diameter -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.White

open MeasureTheory Filter Finset StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root
open Scaling.Equator.Window
open scoped ENNReal Classical

open Pulse Block

variable {ν : Grid.Law} {η K M ε : ℝ}

theorem uniform (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hη : 0 < η) (hK : 0 < K)
    (hg : ∀ r, Charge.Regular (boxSum ν) (3/2 + η) K r)
    (hM : 0 < M) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ᶠ L : ℕ in atTop, ∀ {I : Type} [Fintype I] {c v : Site}
      {C : I → Finset Site} {A B : Finset I} {w : I → ℝ} {Y : Bool → Ramp.Panel},
      Test ν M d c L v C A B w Y → ∀ J ∈ pinsets v,
        difference (law (center c L v) (5 * width L)) (region c L J)
          (both C A B w) (point C A w) (matrix C A) / 2 ≤ ε := by
  obtain ⟨F,hF,hfar⟩ := Far.estimate hν ht
  have henv := Cost.envelope_regular hν ht hη hK hg hM
  obtain ⟨u,hu,hbill⟩ := Cost.block_bill hν henv hM (show 0 < ε/4 by positivity)
  let a := min 1 u
  have ha : 0 < a := lt_min one_pos hu
  have ha' : a ≤ 1 := min_le_left ..
  let P := Error.price F a
  have hP : 0 < P := Error.price_pos hF ha
  obtain ⟨k,hk,h₀⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (P*M*(4/a)^3)).eventually_le_const hε).and
    (eventually_gt_atTop 0)).exists
  let d := min (a/128) (1/(k:ℝ))
  have hd : 0 < d := by unfold d; positivity
  have hs : d ≤ a/128 := min_le_left ..
  have hk' : d ≤ 1/(k:ℝ) := min_le_right ..
  have hw : Tendsto (fun L : ℕ => a * (width L : ℝ)) atTop atTop := by
    refine Tendsto.const_mul_atTop ha (tendsto_natCast_atTop_atTop.comp ?_)
    exact tendsto_atTop_mono (f := fun L : ℕ => L) (fun L => by unfold width; omega) tendsto_id


  refine ⟨d,hd,hs.trans (by linarith),?_⟩
  filter_upwards [hbill,hw.eventually_ge_atTop 4] with L hb hl
  intro I _ c v C A B w Y h J hj
  let W := width L
  let S := region c L J
  have hclose (p q : Coordinate C A B) (_ : position C A B p ∉ S)
      (hp : mask C A B S (a*W) p q = true) :
      Cost.Near S (u*W) (position C A B p) (position C A B q) := by
    have hv : a * (W:ℝ) ≤ u * W :=
      mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg _)
    rcases mask_near (show 0 ≤ a * (W:ℝ) by positivity) (h.diameter hs) p q hp with
      ⟨x,hx,he⟩ | he
    · exact .inl ⟨x,hx,he.trans (by linarith only [hv])⟩
    exact .inr (he.trans (by linarith only [hv]))
  have he := hb c v J hj (position C A B) (amplitude C A B w) (mask C A B S (a*W))
    h.position_inside (twice h.cells h.separate) (fun i => (h.positive _).le)
    (fun i => h.bound _) hclose
  obtain ⟨h₁,h₂,h₃⟩ := Block.cutoff_bounds ha ha' hl
  have ht' := Block.approximation hν hP hM h₁ h₂ h₃ hk
  refine (div_le_iff₀ zero_lt_two).mpr
    ((h.defect_bound hν hfar hF hM ha ha' h₀ hl hs hk' S).trans ?_)
  exact (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)) ht').trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.White
end
