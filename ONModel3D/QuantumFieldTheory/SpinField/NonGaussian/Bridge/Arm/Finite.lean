module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Source
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.DivergenceSector

/-!
# The ordinary current from the origin to a fixed sink

The convention of `Bridge.Graph` assigns to a step from `i` to `j` the
character `z j / z i`. Consequently `XY.Current.divergence` counts the
negative of physical outflow. The dipole insertion is `z 0 / z b`.
Only the blue, free coupling is used.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY XY.Current
open scoped Topology InnerProductSpace

variable {β : ℝ} {Λ : Finset Site} {B : Type} [Fintype B]

def sinkCharge (Λ : Finset Site) (b : Site) : Charge ↥Λ := inside Λ 0 / inside Λ b

theorem relabel_sinkCharge {b : Site} (h0 : (0 : Site) ∈ Λ) (hb : b ∈ Λ) :
    relabel Subtype.val (sinkCharge Λ b) = evaluation 0 / evaluation b := by
  rw [sinkCharge, inside, inside, dite_eq_left h0, dite_eq_left hb, map_div,
    relabel_evaluation, relabel_evaluation]

theorem box_fourier (β : ℝ) (Λ : Finset Site) (p : Charge ↥Λ) :
    fourier (bondCharge Λ) (interaction .blue β Λ) p =
      readCharge (freeLaw β Λ) (relabel Subtype.val p) := by
  have he : extendCharge (Finset.Subset.refl Λ) p = p := DFunLike.ext _ _ fun _ => rfl
  rw [readCharge_moment, freeLaw_moment β (Finset.Subset.refl Λ), he]
  rfl

theorem sink_fourier (β : ℝ) {b : Site} (h0 : (0 : Site) ∈ Λ) (hb : b ∈ Λ) :
    fourier (bondCharge Λ) (interaction .blue β Λ) (sinkCharge Λ b) =
      spinTwoPoint (freeLaw β Λ) b := by
  rw [box_fourier, relabel_sinkCharge h0 hb, readCharge_dipole]
  rfl

/-- The neutral character supplied by deleting the specified labelled arrows. -/
def windowCharge (j : B ↪ LatticeArrow) (k : B → ℕ) : Charge Site :=
  relabel Subtype.val (word j k)

theorem local_windowCharge (j : B ↪ LatticeArrow) (k : B → ℕ) :
    LocalCharge (windowCharge j k) := by
  filter_upwards [eventually_ge_atTop (sites j)] with Λ h z w hw
  exact congrArg (word j k) (funext fun i => hw i.val (h i.property))

theorem windowCharge_lift (j : B ↪ LatticeArrow) (h : sites j ⊆ Λ) (k : B → ℕ) :
    relabel Subtype.val (monomial (direction (bondCharge Λ) ∘ liftArrow j h) k) =
      windowCharge j k := by
  rw [← word_extend]
  exact DFunLike.ext _ _ fun _ => rfl

/-- Fourier ratio for the deleted arrows, including both external labels. -/
def sinkRatio (μ : ProbabilityMeasure (SpinConfiguration 2)) (b : Site)
    (j : B ↪ LatticeArrow) (k : B → ℕ) : ℝ :=
  readCharge μ (evaluation 0 / evaluation b * windowCharge j k) / spinTwoPoint μ b

open scoped Classical in
/-- `sourceLaw` in the finite free box. The vacuum is a default on the
initial volumes where the chosen sector cannot yet be normalized. -/
def boxSource (hβ : 0 ≤ β) (b : Site) (Λ : Finset Site) : ProbabilityMeasure Counts :=
  if hp : 0 < fourier (bondCharge Λ) (interaction .blue β Λ) (sinkCharge Λ b) then
    (sourceLaw (bondCharge Λ) (interaction_nonneg .blue hβ Λ) hp).map (extendCounts Λ)
  else Current.volume .blue hβ Λ

variable {b : Site}

theorem boxSource_eq (hβ : 0 ≤ β) (h0 : (0 : Site) ∈ Λ) (hb : b ∈ Λ)
    (hp : 0 < spinTwoPoint (freeLaw β Λ) b) :
    boxSource hβ b Λ =
      (sourceLaw (bondCharge Λ) (interaction_nonneg .blue hβ Λ)
        (p := sinkCharge Λ b) (by rwa [sink_fourier β h0 hb])).map (extendCounts Λ) := by
  rw [boxSource, dite_eq_left (show 0 < fourier (bondCharge Λ)
    (interaction .blue β Λ) (sinkCharge Λ b) by rwa [sink_fourier β h0 hb])]

theorem boxSource_falling (hβ : 0 ≤ β) (h0 : (0 : Site) ∈ Λ) (hb : b ∈ Λ)
    (hp : 0 < spinTwoPoint (freeLaw β Λ) b) (j : B ↪ LatticeArrow) (h : sites j ⊆ Λ)
    (k : B → ℕ) :
    Integrable (fun m => falling (sample j m) k) (boxSource hβ b Λ).toMeasure ∧
      factorialMoment (boxSource hβ b Λ) j k =
        ratePower (fun _ => β/2) k * sinkRatio (freeLaw β Λ) b j k := by
  have hc : 0 < fourier (bondCharge Λ) (interaction .blue β Λ) (sinkCharge Λ b) := by
    rwa [sink_fourier β h0 hb]
  have he := sourceLaw_falling_restrict (bondCharge Λ) (interaction_nonneg .blue hβ Λ) hc
    (liftArrow j h) k
  rw [rate_lift, sink_fourier β h0 hb, box_fourier, map_mul,
    relabel_sinkCharge h0 hb, windowCharge_lift] at he
  have hf := measurable_falling j k
  have hm := measurable_of_countable (extendCounts Λ)
  rw [boxSource_eq hβ h0 hb hp, factorialMoment, ProbabilityMeasure.toMeasure_map,
    integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable,
    integral_map hm.aemeasurable hf.aestronglyMeasurable]
  have hr (m : Multiplicity Λ) : sample j (extendCounts Λ m) = m ∘ liftArrow j h :=
    extendCounts_restrict j h m
  simp only [Function.comp_def, hr, sinkRatio]
  exact he

/-- In the convention of the directed characters, the sink has net
divergence +1 and the origin −1. The two cancel if the sites coincide. -/
theorem boxSource_divergence (hβ : 0 ≤ β) (h0 : (0 : Site) ∈ Λ) (hb : b ∈ Λ)
    (hp : 0 < spinTwoPoint (freeLaw β Λ) b) {x : Site} (hx : x ∈ Λ) :
    ∀ᵐ m ∂(boxSource hβ b Λ).toMeasure, divergence m x = dipole b 0 x := by
  have hc : 0 < fourier (bondCharge Λ) (interaction .blue β Λ) (sinkCharge Λ b) := by
    rwa [sink_fourier β h0 hb]
  rw [boxSource_eq hβ h0 hb hp, ProbabilityMeasure.toMeasure_map,
    ae_map_iff (measurable_of_countable (extendCounts Λ)).aemeasurable
      (measurableSet_eq_fun (measurable_divergence x) measurable_const)]
  filter_upwards [sourceLaw_support _ (interaction_nonneg .blue hβ Λ) hc] with m hm
  let a : ↥Λ := ⟨0,h0⟩
  let u : ↥Λ := ⟨b,hb⟩
  have hs : sinkCharge Λ b = integerCharge (-(dipole u a)) := by
    rw [integerCharge_neg, integerCharge_dipole, inv_div, sinkCharge, inside, inside,
      dite_eq_left h0, dite_eq_left hb]
  rw [hs] at hm
  have ht := (neg_insertion_iff_divergence m (dipole u a)).mp hm ⟨x,hx⟩
  refine ht.trans ?_
  simp [dipole, Pi.single_apply, a, u, Subtype.ext_iff]

/-- Factorial moments at fixed sink after exhausting the lattice. -/
def sinkTable (β : ℝ) (b : Site) : Table :=
  fun j k => ratePower (fun _ => β/2) k * sinkRatio (freeState β) b j k

theorem sinkLimit (hβ : 0 < β) (b : Site) :
    LocalLimit (boxSource hβ.le b) atTop (sinkTable β b) := by
  have ht : Tendsto (freeLaw β) atTop (𝓝 (freeState β)) :=
    tendsto_freeLaw hβ.le (Ω := id) (fun S => eventually_ge_atTop S)
  have hg := ((continuous_spinTwoPoint 2 b).tendsto _).comp ht
  have hp := half_pos (spinTwoPoint_pos hβ b)
  have hl := hg.eventually (lt_mem_nhds (half_lt_self (spinTwoPoint_pos hβ b)))
  constructor
  intro B _ j
  have he : ∀ᶠ Λ : Finset Site in atTop, ∀ k,
      Integrable (fun m => falling (sample j m) k) (boxSource hβ.le b Λ).toMeasure ∧
      factorialMoment (boxSource hβ.le b Λ) j k =
        ratePower (fun _ => β/2) k * sinkRatio (freeLaw β Λ) b j k := by
    filter_upwards [eventually_ge_atTop ({0,b} : Finset Site),
      eventually_ge_atTop (sites j), hl] with Λ h h' hx
    exact boxSource_falling hβ.le (h (by simp)) (h (by simp)) (hp.trans hx) j h'
  constructor
  · refine ⟨fun _ => β/2, 1 / (spinTwoPoint (freeState β) b / 2), ?_⟩
    filter_upwards [he,hl] with Λ h hx
    refine ⟨fun k => (h k).1, fun k => ?_⟩
    rw [(h k).2, mul_comm (1 / _), sinkRatio]
    exact mul_le_mul_of_nonneg_left
      (div_le_div₀ zero_le_one ((le_abs_self _).trans (abs_readCharge_le _ _)) hp hx.le)
      (ratePower_nonneg (fun _ => div_nonneg hβ.le zero_le_two) _)
  · intro k
    have hc := ((continuous_readCharge (evaluation 0 / evaluation b *
      windowCharge j k)).tendsto _).comp ht
    exact ((hc.div hg (spinTwoPoint_pos hβ b).ne').const_mul
      (ratePower (fun _ => β/2) k)).congr' (he.mono fun _ h => (h k).2.symm)

/-- The one-current law on the full lattice with the two endpoints fixed.
No limiting direction or arm law has been chosen. -/
def sinkLaw (hβ : 0 < β) (b : Site) : ProbabilityMeasure Counts := (sinkLimit hβ b).law

theorem sinkLaw_divergence (hβ : 0 < β) (b : Site) :
    ∀ᵐ m ∂(sinkLaw hβ b).toMeasure, ∀ x : Site, divergence m x = dipole b 0 x := by
  refine (sinkLimit hβ b).flux _ fun x => ?_
  filter_upwards [eventually_response_pos hβ b, eventually_ge_atTop ({0,b,x} : Finset Site)]
    with Λ ht h
  have ho : (0 : Site) ∈ Λ := h (by simp)
  have hb : b ∈ Λ := h (by simp)
  rw [freeResponse_of_mem _ _ ho hb] at ht
  exact boxSource_divergence hβ.le ho hb ht (h (by simp))

theorem sinkLaw_totalVariation (hβ : 0 < β) (b : Site) (j : B ↪ LatticeArrow) :
    Tendsto (fun Λ => ∑' k, |(boxSource hβ.le b Λ).toMeasure.real (observation j k) -
      (sinkLaw hβ b).toMeasure.real (observation j k)|) atTop (𝓝 0) :=
  (sinkLimit hβ b).totalVariation j

theorem sinkLaw_falling (hβ : 0 < β) (b : Site) (j : B ↪ LatticeArrow) (k : B → ℕ) :
    Integrable (fun m => falling (sample j m) k) (sinkLaw hβ b).toMeasure ∧
      factorialMoment (sinkLaw hβ b) j k =
        ratePower (fun _ => β/2) k * sinkRatio (freeState β) b j k :=
  (sinkLimit hβ b).integral j k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm
end
