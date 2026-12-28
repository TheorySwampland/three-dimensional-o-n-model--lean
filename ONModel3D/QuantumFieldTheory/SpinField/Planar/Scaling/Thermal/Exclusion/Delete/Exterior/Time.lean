module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Physical

/-! An integer family of signed board measurements gives every
physical time by the genuine lattice transition. The same argument
identifies the physical one-step evolution on the point orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber)
open Detection.Positive (Family sample)
open Detection.Positive.Axial (shifted)
open Detection.Positive.Cross (Frame Space wave)
open Detection.Mixing (borel Advances Priced Tested Projection)
open scoped InnerProductSpace

variable {ι : Type*} {l : Filter ι} {N p q : ι → ℕ} {P : Fiber}
    {C D : Frame P l} {K : Family N Detection.Positive.Axial.width}
    {d a b y s t : ℝ} {x v : P.E} {ξ : ℝ → P.E}

theorem field_of_aligned {w : Detection.Mixing.Resolution P} {D : P.E →L[ℝ] P.E}
    {χ : P.Charge} {M : ℝ} {A : ℝ → Frame P l} (hn : Tendsto N l atTop)
    (hp : Detection.Positive.Point P χ l atTop N Detection.Positive.Axial.width w K M)
    (ha : Detection.Positive.Cross.Aligned A w D K)
    (ht : ∀ (m : ℤ) (b : ℝ), (2:ℝ)^m < b → ∀ k : ι → ℕ,
      Tendsto (fun i => (k i : ℝ) / N i) l (𝓝 (b-(2:ℝ)^m)) →
        Advances (A ((2:ℝ)^m)) C k (((2:ℝ)^m)^(-P.bottom χ) • D (P.ground χ)) (ξ b)) :
    PointField C ξ (P.bottom χ) K :=
  field_of_integer A hn (fun m _ hu => ha.physical hp m hu) ht

theorem PlaneLimit.unique [l.NeBot] (h : PlaneLimit C d K a x)
    (h' : PlaneLimit C d K a v) (hn : Tendsto N l atTop) (ha : 0 < a) : x = v := by
  have : ((atTop : Filter ℕ).curry l).NeBot := by
    constructor
    intro he
    have hu : ∀ᶠ _ in (atTop : Filter ℕ).curry l, False := by simp [he]
    obtain ⟨_,hu⟩ := (eventually_curry_iff.mp hu).exists
    exact hu.exists.choose_spec
  have ht := (h _ (radius_limit hn ha)).add (h' _ (radius_limit hn ha))
  rw [zero_add] at ht
  have he : Tendsto (fun z : ℕ × ι => dist (C.lift z.2 x) (C.lift z.2 v))
      (atTop.curry l) (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht
    exact (dist_triangle _ _ _).trans (add_le_add (dist_comm _ _).le le_rfl)
  simp only [dist_eq_norm,← map_sub] at he
  have hs : Tendsto Prod.snd ((atTop : Filter ℕ).curry l) l :=
    tendsto_snd.mono_left curry_le_prod
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique ((C.norm (x-v)).comp hs) he))

theorem PointField.step [l.NeBot] (h : PointField C ξ d K) (hn : Tendsto N l atTop)
    (H : P.E →L[ℝ] P.E)
    (hh : ∀ z : P.E, ∀ k : ι → ℕ, Tendsto (fun i => (k i:ℝ)/N i) l (𝓝 1) →
      Advances C C k z (H z)) (ha : 0 < a) :
    H (ξ a) = ξ (a+1) := by
  have he := (h a ha).later hn ha (lt_add_one a) (D := C) (y := H (ξ a))
    (fun k hk => hh _ _ (by rwa [add_sub_cancel_left] at hk))
  exact he.unique (h _ (by positivity)) hn (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
