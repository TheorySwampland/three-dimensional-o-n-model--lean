module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Face.Section
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Face.Control

/-! The mirror norm of an arbitrary local input splits into the part
on the magnetic range and the distance to this range. The first part is
governed by the radial state, and the second is measured by any one
magnetic cylinder. Nothing is assumed on the size of the range. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Face

open Filter MeasureTheory Critical NonGaussian StatisticalMechanics
open Stiffness.Markov (reindex)
open Recovery.Plane (Realization face face_le space Sides)
open Recovery.Strong.Mesh (field)
open Recovery.Strong.Exterior (Cylinder)
open Recovery.Plane.Embedding (lattice whole realVector inner_lattice)
open Eliminate (step)
open Eliminate.Origin (Presents Rotated.realization)
open Eliminate.Origin.Outside (turn turn_preserving)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (family Whole)
open Equator.Rigid (normalizedLaw)
open Letter.Packet.Field.Radial (System interior inward)
open Recovery.Layer.Match.Sphere (unit)
open Stress.Fixed (Observable IsBoundedObservable)
open scoped Topology InnerProductSpace ComplexInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure Ω} {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {τ : Field 2 → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {N h : ℕ → ℕ}
    {Q : FieldLaw 2} {Δ c : ℝ} {R : Spacing} {U : Ultrafilter ℕ}
    {P : interior Q 0 unit} {Z : ℕ → Observable}

/-- A magnetic vector with the same pairings as the projected input is
bounded by the propagated radial state. -/
theorem state (q : Realization ρ ν.toMeasure (normalizedLaw Q) π G
      (fun i => field S z (a i)))
    (hτ : MeasurePreserving τ (normalizedLaw Q).toMeasure (normalizedLaw Q).toMeasure)
    (q' : Realization ρ ν.toMeasure (normalizedLaw Q)
      (fun i => reindex (turn (h i)).symm ∘ π i) (τ ∘ G) (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 (normalizedLaw Q)))
    (hn : (normalizedLaw Q).toMeasure ≠ Measure.dirac (0 : Field 2))
    (s : System Q Δ) (ht : Tendsto (fun i => (a i).val * (h i : ℝ)) atTop (𝓝 c))
    (hr : 1 ≤ R.val) (hR : R.val < c) (hh : ∀ᶠ i in atTop, N i < h i)
    (hZ : ∀ i, IsBoundedObservable (Z i))
    (hP : Presents ν Z ρ π G N U P) {v : Ultra.sections (family ν)}
    (hv : ∀ᶠ i in U, ⇑(v.val i).val =ᵐ[ν.toMeasure] fun σ =>
      (ν.toMeasure[Z i ∘ reindex (turn (h i)) | face] σ : ℂ))
    {x : space (normalizedLaw Q)}
    (hx : ∀ y : space (normalizedLaw Q),
      ⟪x,y⟫ = ⟪Ultra.vector U v,Ultra.vector U (lattice q' y)⟫) :
    ‖x‖ ≤ ‖step Q Δ R.val⁻¹ (inward s 0 unit P)‖ := by
  apply Eliminate.Origin.Face.norm_of_bounded (norm_nonneg _)
  intro y hy C hc hb
  obtain ⟨Y,hY,hs,he⟩ := Eliminate.Origin.Face.tested q hτ q' hν hS ha hl hn hh y hy hc hb
  have ho := Eliminate.Origin.Far.mem q hν hS ha hl hn s ht hR Y (.of_forall hs)
  have hp := hP Y
  have hm := Ultra.inner_vector U v (lattice q' (realVector y hy))
  rw [← hx] at hm
  have h' : ⟪x,realVector y hy⟫ = (⟪P.val,Y.magnetic⟫_ℝ : ℂ) := by
    refine tendsto_nhds_unique hm
      (((Complex.continuous_ofReal.tendsto _).comp hp).congr' ?_)
    filter_upwards [hv] with i hi
    exact (Eliminate.Origin.Face.inner hν (hZ i) (Y.bounded i) (hs i) hi (he i)).symm
  rw [h',Complex.ofReal_im,Complex.ofReal_re,← hY]
  exact ⟨rfl,hP.cost s hr Y ho hp⟩

private theorem split {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →ₗᵢ[ℂ] H) (v : H) (w : E) {A : ℝ}
    (h : ∀ x : E, (∀ y : E, ⟪x,y⟫_ℂ = ⟪v,T y⟫_ℂ) → ‖x‖ ≤ A) :
    ‖v‖ ≤ A + ‖v - T w‖ := by
  let K := LinearMap.range T.toLinearMap
  have hK : IsComplete (K : Set H) :=
    show IsComplete (Set.range T) from T.isometry.isUniformInducing.isComplete_range
  let : CompleteSpace K := hK.completeSpace_coe
  obtain ⟨x,hx⟩ := (K.starProjection_apply_mem v)
  change T x = K.starProjection v at hx
  have hz : ‖x‖ ≤ A := h x fun y => by
    rw [← T.inner_map_map,hx]
    have hy : K.starProjection (T y) = T y := K.starProjection_eq_self_iff.mpr ⟨y,rfl⟩
    rw [K.inner_starProjection_left_eq_right v (T y),hy]
  have ho : Kᗮ.starProjection v = Kᗮ.starProjection (v - T w) := by
    rw [map_sub,show Kᗮ.starProjection (T w) = 0 from
      Kᗮ.starProjection_apply_eq_zero_iff.mpr
        (K.le_orthogonal_orthogonal ⟨w,rfl⟩),sub_zero]
  have ht := norm_add_le (K.starProjection v) (Kᗮ.starProjection v)
  rw [K.starProjection_add_starProjection_orthogonal v] at ht
  refine ht.trans (add_le_add ?_ ?_)
  · rw [← hx,T.norm_map]
    exact hz
  · rw [ho]
    exact Kᗮ.norm_starProjection_apply_le _

variable {V V' : Set (QFTInfra.Foundation.Point 2)} {Y : Field 2 → ℝ} {η : ℝ}

/-- One magnetic cylinder in the frame of the turned plane suffices to
measure the hidden part. -/
theorem mirror (q : Realization ρ ν.toMeasure (normalizedLaw Q) π G
      (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 (normalizedLaw Q)))
    (hn : (normalizedLaw Q).toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop)
    (s : System Q Δ) (hc : Tendsto (fun i => (a i).val * (h i : ℝ)) atTop (𝓝 c))
    (hr : 1 ≤ R.val) (hR : R.val < c) (hh : ∀ᶠ i in atTop, N i < h i)
    (hZ : ∀ i, IsBoundedObservable (Z i)) (hP : Presents ν Z ρ π G N U P)
    {v : Ultra.sections (family ν)}
    (hv : ∀ᶠ i in atTop, ‖v.val i‖ = Stress.Fixed.Shell.mirror ν (Z i) (h i) ∧
      (⇑(v.val i).val =ᵐ[ν.toMeasure] fun σ =>
        (ν.toMeasure[Z i ∘ reindex (turn (h i)) | face] σ : ℂ)))
    (hs : Sides V V') (hY : Cylinder V Y)
    (hd : ∀ᶠ i in U, Eliminate.Origin.Cube.l2 ν.toMeasure
      (ν.toMeasure[Z i ∘ reindex (turn (h i)) - Y ∘ field S z (a i) | face]) ≤ η) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in U, Stress.Fixed.Shell.mirror ν (Z i) (h i) ≤
      ‖step Q Δ R.val⁻¹ (inward s 0 unit P)‖ + η + ε := by
  obtain ⟨τ,hτ,q'⟩ := Rotated.realization q hν hS ha hl hc
  obtain ⟨y,w,hy,hw⟩ := cylinder q' hν hS ha hl hn hu hs hY
  have hf := hv.filter_mono hu
  have hdist : ‖Ultra.vector U v - Ultra.vector U (lattice q' w)‖ ≤ η := by
    rw [hw,← map_sub]
    refine le_of_tendsto (Ultra.norm_vector U (v-y)) ?_
    filter_upwards [hf,hd] with i hi he
    have h₁ : Integrable (Z i ∘ reindex (turn (h i))) ν.toMeasure :=
      (turn_preserving hν (h i)).integrable_comp_of_integrable ((hZ i).integrable ν)
    have h₂ : MemLp (Y ∘ field S z (a i)) 2 ν.toMeasure :=
      hY.memLp_comp ν.toMeasure (q.measurable i)
    have h₃ : MemLp (Z i ∘ reindex (turn (h i)) - Y ∘ field S z (a i)) 2 ν.toMeasure := by
      obtain ⟨B,hB⟩ := (hZ i).2
      exact ((MemLp.of_bound (hZ i).1.aestronglyMeasurable B
        (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hB σ))).comp_measurePreserving
          (turn_preserving hν (h i))).sub h₂
    refine (norm_real (v := v.val i - y.val i) (h₃.condExp (m := face) one_le_two) ?_).trans_le he
    refine (Lp.coeFn_sub _ _).trans ?_
    filter_upwards [hi.2,hy i,condExp_sub h₁ (h₂.integrable one_le_two) face]
      with σ hσ hσ' he'
    rw [Pi.sub_apply,hσ,hσ',he',Pi.sub_apply,Complex.ofReal_sub]
  have hb := split (whole q' hν hS ha hl hn hu) (Ultra.vector U v) w fun x hx =>
    state q hτ q' hν hS ha hl hn s hc hr hR hh hZ hP (hf.mono fun _ hi => hi.2) hx
  intro ε hε
  filter_upwards [hf,(Ultra.norm_vector U v).eventually_le_const
    (((hb.trans (add_le_add_right hdist _))).trans_lt (lt_add_of_pos_right _ hε))] with i hi he'
  exact hi.1.symm.trans_le he'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Face
end
