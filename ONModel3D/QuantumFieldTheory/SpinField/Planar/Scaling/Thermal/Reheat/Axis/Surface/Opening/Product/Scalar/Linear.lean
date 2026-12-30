module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Scalar.Project

/-! Lift each thermal reading to the same coupling before adding them
or projecting onto a transported record. The ultrafilter index of
a reading may include independent inner cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Scalar

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Loop.Time.Light
open UniqueCFT.Entropy
open Recovery.Plane.Transport (embed embedded pulled_le project_sample)
open UniqueCFT.Entropy.Kosaki (projection_dist_le)
open Equator.Contact.Outer.Multiply.Scalar (iff_tendsto)
open scoped Topology

variable {Ξ ι : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {μ : FieldLaw 2} {β : ℕ → Band} {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {j : ι → ℕ} {V : Ultrafilter ι} {f F : ι → Config → ℝ}

def lift (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure) (j : ι → ℕ)
    (h : ∀ p, MemLp (f p) 2 (XY.freeState (β (j p))).toMeasure) (p : ι) : Lp ℝ 2 ρ :=
  embed (hπ (j p)) ((h p).toLp (f p))

theorem lift_ae (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure) (j : ι → ℕ)
    (h : ∀ p, MemLp (f p) 2 (XY.freeState (β (j p))).toMeasure) (p : ι) : ⇑(lift hπ j h p) =ᵐ[ρ] f p ∘ π (j p) :=
  embedded (hπ (j p)) (h p).coeFn_toLp

theorem iff_lift (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure)
    (hg : MeasurePreserving g ρ μ.toMeasure) (h : ∀ p, MemLp (f p) 2 (XY.freeState (β (j p))).toMeasure) :
    Scalar ρ μ π g j V f ↔ ∃ x : Lp ℝ 2 μ.toMeasure, Tendsto (lift hπ j h) V (𝓝 (embed hg x)) :=
  iff_tendsto hg (lift_ae hπ j h)

theorem congr (h : Scalar ρ μ π g j V f) (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure)
    (he : ∀ᶠ p in V, f p =ᵐ[(XY.freeState (β (j p))).toMeasure] F p) : Scalar ρ μ π g j V F := by
  obtain ⟨x,hx⟩ := h
  refine ⟨x,hx.congr' ?_⟩
  filter_upwards [he] with p hp
  refine integral_congr_ae ?_
  filter_upwards [(hπ (j p)).quasiMeasurePreserving.ae_eq_comp hp] with ξ hξ
  change f p (π (j p) ξ) = F p (π (j p) ξ) at hξ
  exact congrArg (fun b => (b - x (g ξ))^2) hξ

theorem add (hf : Scalar ρ μ π g j V f) (hF : Scalar ρ μ π g j V F)
    (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure) (hg : MeasurePreserving g ρ μ.toMeasure)
    (hm : ∀ p, MemLp (f p) 2 (XY.freeState (β (j p))).toMeasure) (hM : ∀ p, MemLp (F p) 2 (XY.freeState (β (j p))).toMeasure) :
    Scalar ρ μ π g j V (fun p σ => f p σ + F p σ) := by
  obtain ⟨x,hx⟩ := (iff_lift hπ hg hm).mp hf
  obtain ⟨y,hy⟩ := (iff_lift hπ hg hM).mp hF
  have hq (p : ι) : ⇑(lift hπ j hm p + lift hπ j hM p) =ᵐ[ρ]
      (fun σ => f p σ + F p σ) ∘ π (j p) :=
    (Lp.coeFn_add _ _).trans ((lift_ae hπ j hm p).add (lift_ae hπ j hM p))
  exact (iff_tendsto hg hq).mpr ⟨x+y,by rw [map_add]; exact hx.add hy⟩

theorem smul (hf : Scalar ρ μ π g j V f) (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure)
    (hg : MeasurePreserving g ρ μ.toMeasure) (hm : ∀ p, MemLp (f p) 2 (XY.freeState (β (j p))).toMeasure) (c : ℝ) :
    Scalar ρ μ π g j V (fun p σ => c * f p σ) := by
  obtain ⟨x,hx⟩ := (iff_lift hπ hg hm).mp hf
  have hq (p : ι) : ⇑(c • lift hπ j hm p) =ᵐ[ρ] (fun σ => c * f p σ) ∘ π (j p) :=
    (Lp.coeFn_smul _ _).trans ((EventuallyEq.rfl : (fun _ : Ξ => c) =ᵐ[ρ] fun _ => c).mul
      (lift_ae hπ j hm p))
  exact (iff_tendsto hg hq).mpr ⟨c • x,by rw [map_smul]; exact hx.const_smul c⟩

theorem sum {I : Type*} (s : Finset I) {b : I → ι → Config → ℝ}
    (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure) (hg : MeasurePreserving g ρ μ.toMeasure)
    (hb : ∀ i ∈ s, Scalar ρ μ π g j V (b i)) (hm : ∀ i ∈ s, ∀ p, MemLp (b i p) 2 (XY.freeState (β (j p))).toMeasure) :
    Scalar ρ μ π g j V (fun p σ => ∑ i ∈ s, b i p σ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Multiply.Scalar.const (j := j) (V := V) (π := π) hg 0)
  | insert i s hi ih =>
    have hsi := ih (fun k hk => hb k (Finset.mem_insert_of_mem hk))
      (fun k hk => hm k (Finset.mem_insert_of_mem hk))
    have h := add (hb i (Finset.mem_insert_self _ _)) hsi hπ hg (hm i (Finset.mem_insert_self _ _))
      (fun p => memLp_finsetSum _ fun k hk => hm k (Finset.mem_insert_of_mem hk) p)
    simpa only [Finset.sum_insert hi] using h

/-- A transported record preserves strong magnetic scalar convergence under conditioning. -/
theorem project {Ξ ι : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {μ : FieldLaw 2} {β : ℕ → Band} {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {j : ι → ℕ} {V : Ultrafilter ι} {f : ι → Config → ℝ} {F : ℕ → Config → Field 2}
    (r : Realization ρ β μ π g F) {D : ℕ → MeasurableSpace Config}
    {J : MeasurableSpace (Field 2)} (hD : Transports ρ β μ π g D J)
    (hj : Tendsto j V atTop) (hf : Scalar ρ μ π g j V f) (hfM : ∀ p, MemLp (f p) 2 (XY.freeState (β (j p))).toMeasure) :
    Scalar ρ μ π g j V (fun p => (XY.freeState (β (j p))).toMeasure[f p | D (j p)]) := by
  let _ : MeasurableSpace (Field 2) := instMeasurableSpaceField 2
  obtain ⟨x,hx⟩ := (iff_lift r.mesh r.field hfM).mp hf
  let I (n : ℕ) := Recovery.Plane.Transport.record ρ (pulled_le (r.mesh n) (hD.le n))
  let x₀ := embed r.field x
  let y := (Recovery.Plane.Transport.record μ.toMeasure hD.limit).starProjection x
  let u := lift r.mesh j hfM
  let q (p : ι) := (I (j p)).starProjection (u p)
  have hq (p : ι) : ⇑(q p) =ᵐ[ρ] (XY.freeState (β (j p))).toMeasure[f p | D (j p)] ∘ π (j p) :=
    project_sample (r.mesh (j p)) (hD.le (j p)) (lift_ae r.mesh j hfM p) (hfM p)
  have hbase : Tendsto (fun n => (I n).starProjection x₀) atTop (𝓝 (embed r.field y)) :=
    germ_limit r (J := ⟨J,hD.limit⟩) hD (u := fun _ => x₀) (x := x) tendsto_const_nhds
  refine (iff_tendsto r.field hq).mpr ⟨y,tendsto_of_tendsto_of_dist (hbase.comp hj) ?_⟩
  have hdist : Tendsto (fun p => dist x₀ (u p)) V (𝓝 0) :=
    (tendsto_iff_dist_tendsto_zero.mp hx).congr fun p => dist_comm (u p) x₀
  exact squeeze_zero (fun _ => dist_nonneg) (fun p => projection_dist_le (I (j p)) x₀ (u p)) hdist

/-- A magnetic scalar already conditioned on a larger record may be conditioned
directly on any smaller transported record. -/
theorem project_of_le {Ξ ι : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {μ : FieldLaw 2} {β : ℕ → Band} {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {j : ι → ℕ} {V : Ultrafilter ι} {f : ι → Config → ℝ} {F : ℕ → Config → Field 2}
    (r : Realization ρ β μ π g F) {D B : ℕ → MeasurableSpace Config}
    (hD : ∀ n, D n ≤ MeasurableSpace.pi) {J : MeasurableSpace (Field 2)}
    (hB : Transports ρ β μ π g B J) (hBD : ∀ n, B n ≤ D n)
    (hj : Tendsto j V atTop) (hf : Scalar ρ μ π g j V (fun p => (XY.freeState (β (j p))).toMeasure[f p | D (j p)]))
    (hfM : ∀ p, MemLp (f p) 2 (XY.freeState (β (j p))).toMeasure) :
    Scalar ρ μ π g j V (fun p => (XY.freeState (β (j p))).toMeasure[f p | B (j p)]) := by
  have h := project r hB hj hf (fun p => (hfM p).condExp one_le_two)
  exact congr h r.mesh (.of_forall fun p => condExp_condExp_of_le (hBD (j p)) (hD (j p)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Scalar
end
