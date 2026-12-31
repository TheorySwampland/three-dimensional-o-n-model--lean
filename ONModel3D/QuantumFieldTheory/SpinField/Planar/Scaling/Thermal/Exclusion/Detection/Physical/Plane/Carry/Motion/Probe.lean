module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Transpose.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Flux.Contour
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Point

/-! Each charged insertion is built from a positive preparation.
The normalization on the remote leg is constant in both widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Flux.Axis

open Filter MeasureTheory StatisticalMechanics
open Wall (Pair vacuum)
open Wall.Separation (fieldMeasure)
open Wall.Separation.Patch (Reading Valid normalizedLaw mass_positive)
open Wall.Separation.Patch.Analytic
open Detection.Positive Detection.Positive.Cross
open Detection.Positive.Cross.Signed (Sector Label)
open Selection.Threshold (Fiber)
open Axial (far conjugate)
open scoped Topology

local notation "Idx" => ℕ × ℕ
variable {Γ : Type*} [AddCommGroup Γ] {U : Ultrafilter ℕ} {L : Ultrafilter Idx}
    {u : ℕ → ℕ} {t e a b : ℝ} {m : ℕ} {P : Fiber} [CompleteSpace P.E]
    {H : Sector P Γ} {A : Frame P (U : Filter ℕ)} {G : Delete.Exterior.Motion P}
    {D : Label Γ → Requirement P (U : Filter ℕ) u} {k : Label Γ}
    {Y : H.Family (Ratio.frame A G) D}


def leg (K : Family u Axial.width) (d : ℝ) (z : Idx) : Reading :=
  Primary.point d K z.1 z.2

omit [CompleteSpace P.E] in
theorem leg_price {χ : P.Charge} {B : ℝ} {K : Family u Axial.width}
    (hn : Tendsto u (U : Filter ℕ) atTop) (hd : 0 ≤ P.bottom χ) (hB : 0 ≤ B)
    (hk : Positive.Preparation P χ (U : Filter ℕ) atTop u Axial.width K B) :
    Walk.Priced (atTop.curry (U : Filter ℕ)) (u ∘ Prod.snd) (leg K (P.bottom χ)) := by
  obtain ⟨q,hq,h⟩ := Wall.Separation.Patch.Density.window_price Current.bounded_twist hd
    (Positive.constant_pos _ hB) hn Axial.width_limit (.of_forall Axial.width_pos)
    (hk.window hn (.of_forall Axial.width_pos))
  exact ⟨_,q,hq,h⟩

def top (Y : H.Family (Ratio.frame A G) D) (k : Label Γ) :=
  leg (conjugate (Y k).K) (P.bottom (H.charge k))

def base (Y : H.Family (Ratio.frame A G) D) (k : Label Γ) :=
  leg (Y k).K (P.bottom (H.charge k))

def weight (H : Sector P Γ) (k : Label Γ) (m : ℕ) :=
  far m ^ (2*P.bottom (H.charge k))

theorem prices (Y : H.Family (Ratio.frame A G) D) (k : Label Γ)
    (hn : Tendsto u (U : Filter ℕ) atTop) :
    Walk.Priced (atTop.curry (U : Filter ℕ)) (u ∘ Prod.snd) (top Y k) ∧
      Walk.Priced (atTop.curry (U : Filter ℕ)) (u ∘ Prod.snd) (base Y k) := by
  have h := leg_price (χ := H.adjoint k) hn (by rw [H.equal]; exact (H.positive k).le)
    (Y k).bound.le (Y k).adj
  rw [H.equal] at h
  exact ⟨h,leg_price hn (H.positive k).le (Y k).bound.le
    ((Y k).point.preparation (H.positive k).le)⟩

theorem raw (p : Pair) (F : Reading) :
    (∫ σ, F σ ∂(fieldMeasure p).toMeasure) = ∫ σ, (p.X σ * p.Y σ) * F σ ∂vacuum := by
  change (∫ σ, F σ ∂vacuum.withDensity (fun σ => ENNReal.ofReal (p.source σ))) = _
  rw [integral_withDensity_eq_integral_toReal_smul p.source_measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [ENNReal.toReal_ofReal (p.source_nonneg σ),smul_eq_mul]
  rfl

theorem raw_zero {ι : Type*} {l : Filter ι} {M : ι → Pair} {W : ι → Reading} {c : ℝ}
    (hc : 0 < c) (hm : Tendsto (fun i => ((fieldMeasure (M i)).mass:ℝ)) l (𝓝 c))
    (hz : Tendsto (fun i => ∫ σ, W i σ ∂(normalizedLaw (fieldMeasure (M i))).toMeasure)
      l (𝓝 0)) :
    Tendsto (fun i => ∫ σ, W i σ ∂(fieldMeasure (M i)).toMeasure) l (𝓝 0) := by
  let : Nonempty (SpinConfiguration 2) := nonempty_of_isProbabilityMeasure vacuum
  have hh := hm.mul hz
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [hm.eventually_const_lt hc] with i hi
  rw [normalizedLaw,(fieldMeasure (M i)).toMeasure_normalize_eq_of_ne_zero (mass_positive hi),
    integral_smul_nnreal_measure,NNReal.smul_def,NNReal.coe_inv,smul_eq_mul,mul_inv_cancel_left₀ hi.ne']

theorem far_round (m n : ℕ) :
    ⌊far m * n⌋ = 2 * ((2^m*n : ℕ) : ℤ) := by
  have he : far m * n = ((2 * ((2^m*n : ℕ) : ℤ) : ℤ) : ℝ) := by
    unfold far
    push_cast
    ring
  rw [he,Int.floor_intCast]

theorem original (hr : Ready Y k m) (hl : (L : Filter Idx) ≤ atTop.curry (U : Filter ℕ))
    (W : Idx → Reading) :
    ∀ᶠ z in (L : Filter Idx),
      (∫ σ, W z σ ∂(fieldMeasure (H.experiments Y k m z k.val)).toMeasure) =
      weight H k m * pair W (top Y k) (base Y k)
        ((fun n => ⌊far m*u n⌋) ∘ Prod.snd) ((fun _ => 0) ∘ Prod.snd) z := by
  filter_upwards [Eventually.filter_mono hl (hr k)] with z hz
  rw [raw,pair,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only [Function.comp_apply]
  rw [hz.1,hz.2,Axial.shifted_eq,far_round]
  have hzero : Wall.Separation.Patch.Density.vertical 0 (base Y k z) σ = base Y k z σ := by
    unfold Wall.Separation.Patch.Density.vertical
    apply congrArg (base Y k z)
    funext x
    simp [QFTInfra.LatticeMaximalCorrelation.translate]
  rw [hzero,mul_comm (_ * sample _ _ _ _)]
  rw [mul_assoc (far m ^ _) _ _,mul_assoc (far m ^ _) _ _]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Flux.Axis
end
