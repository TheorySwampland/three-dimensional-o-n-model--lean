module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Window

/-! Pairings of rescaled legs. In the free state they converge to the double integral of the magnetic profile, and for a fixed scale the finite boxes converge to the free state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open Harmonic (Label kernel)
open Harmonic.Limit (Joint value)
open Harmonic.Pair (Mode labels profile kernel_eq profile_pos)
open Harmonic.Spatial (point index)
open Long.Profile (Selected)
open scoped Topology
variable {α : Type*} {f : Filter α} {v : α → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {η R M : ℝ} {n L : ℕ} {a b : Point 2 → ℝ}

/-- The pairing of two rescaled legs in the free state. -/
def legPair (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) (a b : Point 2 → ℝ) :=
  ∑' x : Site × Site, leg ν n a x.1 * leg ν n b x.2 * twoPoint ν (x.1-x.2)

def pairing (ν : ProbabilityMeasure (SpinConfiguration 2)) (f : Filter α) (v : α → ℕ)
    (a b : Point 2 → ℝ) :=
  ∫ X : Fin 2 → Point 2, a (X 0) * b (X 1) * profile ν f v .magnetic (X 0-X 1)

def pairLabel : Fin 2 ⊕ Empty → Label := Sum.elim (labels .magnetic) Empty.elim

theorem pair_kernel (hν : IsFreeBoundaryState betaChi ν) (r : ℕ) (x : Fin 2 → Site) (z : Empty → Site) :
    kernel ν r pairLabel (Sum.elim x z) = twoPoint ν (x 0-x 1) / axial ν r := by
  let e : Fin 2 ≃ Fin 2 ⊕ Empty := (Equiv.sumEmpty (Fin 2) Empty).symm
  rw [← Harmonic.Limit.reindex e r ν pairLabel (Sum.elim x z),show pairLabel ∘ e = labels .magnetic from rfl,
    show Sum.elim x z ∘ e = ![x 0,x 1] from by funext i; fin_cases i <;> rfl,kernel_eq hν]
  rfl

theorem pair_value [f.NeBot] (h : Joint ν η f v) {X : Fin 2 → Point 2} (hX : X 0 ≠ X 1)
    (Z : Empty → Point 2) :
    value ν f v pairLabel (Sum.elim X Z) = profile ν f v .magnetic (X 0-X 1) := by
  have hi : Function.Injective (Sum.elim X Z) := by
    refine Sum.elim_injective.mpr ⟨?_,fun i => i.elim,fun _ j => j.elim⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact (hX hij).elim | exact (hX hij.symm).elim
  refine tendsto_nhds_unique (h.point pairLabel hi) ?_
  have hs := Harmonic.Pair.subtract h .magnetic hX (x := fun a => index (v a) (X 0))
    (y := fun a => index (v a) (X 1)) (Harmonic.Spatial.grid_limit h.grows tendsto_const_nhds)
    (Harmonic.Spatial.grid_limit h.grows tendsto_const_nhds)
  refine hs.congr fun a => ?_
  rw [Harmonic.Limit.sample,show index (v a) ∘ Sum.elim X Z =
    Sum.elim (fun k => index (v a) (X k)) (fun i => index (v a) (Z i)) by funext i; cases i <;> rfl,
    pair_kernel h.free]
  rfl

theorem legPair_smear (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) (a b : Point 2 → ℝ) :
    legPair ν n a b = smear ν n ![a,b] pairLabel Empty.elim := by
  have he := (finTwoArrowEquiv Site).tsum_eq
    (fun x : Site × Site => leg ν n a x.1 * leg ν n b x.2 * twoPoint ν (x.1-x.2))
  rw [legPair,← he,smear,← tsum_mul_left]
  refine tsum_congr fun x => ?_
  have hu := legUnit_sq hν n
  have hp := legUnit_pos hν n
  have hA := axial_pos hν (2^n)
  have hk := pair_kernel hν (2^n) x Empty.elim
  rw [integrand,hk,Fin.prod_univ_two]
  change a (point n (x 0))/legUnit ν n*(b (point n (x 1))/legUnit ν n)*twoPoint ν (x 0-x 1) =
    (((2:ℝ)^n)^3)⁻¹^2*(a (point n (x 0))*b (point n (x 1))*(twoPoint ν (x 0-x 1)/axial ν (2^n)))
  rw [show a (point n (x 0))/legUnit ν n*(b (point n (x 1))/legUnit ν n)*twoPoint ν (x 0-x 1) =
    a (point n (x 0))*b (point n (x 1))*twoPoint ν (x 0-x 1)/legUnit ν n^2 by field_simp,hu]
  field_simp

/-- The pairing of two profiles in the scaling limit. -/
theorem legPair_limit [f.NeBot] (h : Joint ν η f v) (hη : 0 ≤ η) (ha : Continuous a) (hb : Continuous b)
    (hR : 0 ≤ R) (has : ∀ X, a X ≠ 0 → ‖X‖ ≤ R) (hbs : ∀ X, b X ≠ 0 → ‖X‖ ≤ R) :
    Integrable (fun X : Fin 2 → Point 2 => a (X 0) * b (X 1) * profile ν f v .magnetic (X 0-X 1)) ∧
    Tendsto (fun i => legPair ν (v i) a b) f (𝓝 (pairing ν f v a b)) := by
  obtain ⟨C,hC,hc⟩ := pair_bound h.free hη
  have hs := smear_limit (κ := Fin 2) (l := Empty) h (p := ![a,b]) (R := R) hR
    (fun k => by fin_cases k <;> assumption) (fun k => by fin_cases k <;> assumption) pairLabel
    (z := fun _ => Empty.elim) (Z := Empty.elim) (fun i => i.elim) (fun i => i.elim)
    (B := fun X => Harmonic.Volume.major (9*C) (X 0-X 1)) (integrable_pair _ _) (fun X => by
      change 0 ≤ Harmonic.Volume.major (9*C) (X 0-X 1)
      unfold Harmonic.Volume.major
      positivity) (by
      filter_upwards [h.grows.eventually hc,h.selected] with i hi hsel X _ hX _
      rw [pair_kernel h.free]
      exact pair_cells hC (hi hsel) fun h => by simpa using (Sum.elim_injective.mp hX).1 h)
  simp_rw [← legPair_smear h.free] at hs
  have he : (fun X => weighted ν f v ![a,b] pairLabel (Sum.elim X Empty.elim)) =ᵐ[volume]
      fun X => a (X 0) * b (X 1) * profile ν f v .magnetic (X 0-X 1) := ?_
  · exact ⟨hs.1.congr he,by rw [pairing,← integral_congr_ae he]; exact hs.2⟩
  filter_upwards [ae_separated (κ := Fin 2) (l := Empty) (Z := Empty.elim) fun i => i.elim] with X hX
  rw [weighted,pair_value h (fun h => by simpa using (Sum.elim_injective.mp hX).1 h)]
  simp [Fin.prod_univ_two]

theorem pairing_pos [f.NeBot] (h : Joint ν η f v) (hη : 0 ≤ η) (ha : Continuous a) (hn : 0 ≤ a)
    (hR : 0 ≤ R) (has : ∀ X, a X ≠ 0 → ‖X‖ ≤ R) (hz : a ≠ 0) : 0 < pairing ν f v a a := by
  obtain ⟨X₀,hX⟩ := Function.ne_iff.mp hz
  have hp : 0 < a X₀ := lt_of_le_of_ne (hn X₀) (Ne.symm hX)
  let O : Set (Fin 2 → Point 2) := {X | 0 < a (X 0) ∧ 0 < a (X 1)}
  have hO : IsOpen O := (isOpen_lt continuous_const (ha.comp (continuous_apply 0))).inter
    (isOpen_lt continuous_const (ha.comp (continuous_apply 1)))
  have hpos : ∀ᵐ X : Fin 2 → Point 2, X 0 ≠ X 1 := by
    filter_upwards [ae_separated (κ := Fin 2) (l := Empty) (Z := Empty.elim) fun i => i.elim] with X hX' h'
    simpa using (Sum.elim_injective.mp hX').1 h'
  have hg (X : Fin 2 → Point 2) (hX : X 0 ≠ X 1) : 0 < profile ν f v .magnetic (X 0-X 1) :=
    profile_pos h .magnetic (sub_ne_zero.mpr hX)
  refine (integral_pos_iff_support_of_nonneg_ae ?_ (legPair_limit h hη ha ha hR has has).1).mpr ?_
  · filter_upwards [hpos] with X hX
    exact mul_nonneg (mul_nonneg (hn _) (hn _)) (hg X hX).le
  · have hm : 0 < volume O := hO.measure_pos volume ⟨fun _ => X₀,hp,hp⟩
    refine hm.trans_le (measure_mono_ae ?_)
    filter_upwards [hpos] with X hX hXO
    exact (mul_pos (mul_pos hXO.1 hXO.2) (hg X hX)).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
end
