module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Flip.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Alternating.Commute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Insertion

/-! Half-turn covariance for the two-copy insertion, including
the support of the transported weight. The two vector integrals
transform on their respective domains of valid placements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open Thermal.Dose
open Double (both both_commute mixed_commute)

theorem continuous_turnPair (i : Fin 3) : Continuous (turnPair i) :=
  ((half_continuous i).comp continuous_fst).prodMk ((half_continuous i).comp continuous_snd)

theorem turn_support (W : Window s) (i : Fin 3) {κ : Location → ℝ}
    (h : tsupport κ ⊆ interior W.site) :
    tsupport (κ ∘ turnPair i) ⊆ interior (W.turn i).site := by
  refine (tsupport_comp_subset_preimage κ (continuous_turnPair i)).trans ?_
  refine Set.Subset.trans (Set.preimage_mono h)
    (interior_maximal ?_ (isOpen_interior.preimage (continuous_turnPair i)))
  intro p hp
  rw [W.turn_site]
  exact ⟨turnPair i p,interior_subset hp,turnPair_twice i p⟩

theorem Profile.turn_insertion (r : Profile K Δ) (hu : Δ ≤ 3/4) (hs : UnitRadius s)
    (W : Window s) (i : Fin 3) {κ : Location → ℝ} (hκ : Continuous κ)
    (t : ℝ) (v : Copies K Δ) :
    let U := both (Leg.flip K Δ i) (Leg.flip K Δ i)
    U (r.insertion hu W hκ t v) =
      r.insertion hu (W.turn i) (hκ.comp (continuous_turnPair i)) t (U v) := by
  let F := Leg.flip K Δ i
  let U := both F F
  let D := flow (magneticExtension K) Δ s
  have hf : IntegrableOn (fun p => κ p • r.linear s p v) W.site :=
    (r.first_integral W hκ).apply_integrable v
  have hq : IntegrableOn (fun u : Location × Location => (κ u.1 * κ u.2) • r.quadratic s u v)
      W.clear := (r.second_integral hu W hκ).apply_integrable v
  dsimp only
  rw [r.insertion_apply,r.insertion_apply,map_add,map_add,map_smul,map_smul,
    W.turn_integral,W.square_integral]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (congrArg ((2*t) • ·) ?_))
    (congrArg (t^2 • ·) ?_)
  · exact both_commute F D D D D (r.geometry.flip_flow hs i) (r.geometry.flip_flow hs i) v
  · rw [← U.integral_comp_comm hf]
    refine setIntegral_congr_fun W.site_compact.measurableSet fun p hp => ?_
    simp only [Function.comp_apply,turnPair_twice,map_smul]
    exact congrArg (κ p • ·) (both_commute F _ _ _ _
      (r.turn_point W i hp) (r.turn_point W i hp) v)
  rw [← U.integral_comp_comm hq]
  refine setIntegral_congr_fun W.clear_measurable fun u hu => ?_
  simp only [Function.comp_apply,turnSquare,turnPair_twice,map_smul]
  exact congrArg ((κ u.1 * κ u.2) • ·) (mixed_commute F _ _ _ _
    (r.turn_quad W i hu true) (r.turn_quad W i hu false) v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
