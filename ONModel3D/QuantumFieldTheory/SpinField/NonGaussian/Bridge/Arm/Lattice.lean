module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Visit

/-!
# Fourier readings at lattice sites

A charge keeps its original site indices while the free boxes grow.
A finite support allows any retraction onto a sufficiently large box.
All limits here refer to the ordinary free state at the given temperature.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open scoped InnerProductSpace Topology

variable {I D : Type} {Λ : Finset Site} {p q : Charge Site} {β : ℝ}

/-- Move the sites of every external label by a specified map. -/
def relabel (f : I → D) : Charge I →* Charge D where
  toFun r := r.comp
    { toFun := fun z => z ∘ f
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_pi fun i => continuous_apply (f i) }
  map_one' := DFunLike.ext _ _ fun _ => rfl
  map_mul' := fun _ _ => DFunLike.ext _ _ fun _ => rfl

theorem relabel_apply (f : I → D) (r : Charge I) (z : D → Circle) :
    relabel f r z = r (z ∘ f) := rfl

theorem relabel_evaluation (f : I → D) (i : I) :
    relabel f (evaluation i) = evaluation (f i) := DFunLike.ext _ _ fun _ => rfl

theorem relabel_labels (f : I → D) (L : List I) :
    relabel f (labels L) = labels (L.map f) := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.map_cons, labels_cons, map_mul, relabel_evaluation, ih, labels_cons]

theorem relabel_clusters (f : I → D) (P N R S : List I) :
    relabel f (clusters P N R S) =
      clusters (P.map f) (N.map f) (R.map f) (S.map f) := by
  simp only [clusters, map_div, relabel_labels]

theorem legSum_map (f : I → D) (L : List I) (g : D → ℝ) :
    legSum (L.map f) g = legSum L (fun a => g (f a)) := by
  rw [legSum, legSum, List.map_map]
  rfl

theorem tendsto_legSum {ι : Type*} {l : Filter ι} (L : List I) {f : ι → I → ℝ} {g : I → ℝ}
    (h : ∀ a ∈ L, Tendsto (fun i => f i a) l (𝓝 (g a))) :
    Tendsto (fun i => legSum L (f i)) l (𝓝 (legSum L g)) := by
  induction L with
  | nil => exact tendsto_const_nhds
  | cons a L ih =>
    exact (h a (by simp)).add (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem eventually_list {ι : Type*} {l : Filter ι} (L : List I) {P : ι → I → Prop}
    (h : ∀ a ∈ L, ∀ᶠ i in l, P i a) : ∀ᶠ i in l, ∀ a ∈ L, P i a := by
  induction L with
  | nil => simp
  | cons a L ih =>
    filter_upwards [h a (by simp), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))] with
      i hi ht b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hi
    · exact ht b hb

/-- Real part of the given circle character under a lattice spin law. -/
def readCharge (μ : ProbabilityMeasure (SpinConfiguration 2)) (p : Charge Site) : ℝ :=
  ∫ σ, XY.re (p (fun x => point (σ x))) ∂μ.toMeasure

theorem continuous_readCharge (p : Charge Site) : Continuous fun μ => readCharge μ p :=
  ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_, XY.continuous_re.comp ((map_continuous p).comp
      (continuous_pi fun x => point.continuous.comp (continuous_apply x)))⟩ :
        C(SpinConfiguration 2, ℝ))

theorem readCharge_moment (μ : ProbabilityMeasure (SpinConfiguration 2)) (r : Charge ↥Λ) :
    readCharge μ (relabel Subtype.val r) = (moment μ r).re := by
  rw [readCharge, ← readings_charge_one, readings]
  apply integral_congr_ae
  filter_upwards with σ
  change XY.re _ = XY.re (r (fun i => point (σ i.val)) * 1)
  rw [mul_one]
  rfl

theorem readCharge_dipole (μ : ProbabilityMeasure (SpinConfiguration 2)) (a b : Site) :
    readCharge μ (evaluation a / evaluation b) =
      ∫ σ, ⟪(σ a).val, (σ b).val⟫_ℝ ∂μ.toMeasure := by
  simp only [readCharge, inner_eq]
  rfl

theorem freeState_dipole (hβ : 0 ≤ β) (a b : Site) :
    readCharge (freeState β) (evaluation a / evaluation b) =
      spinTwoPoint (freeState β) (b-a) := by
  rw [readCharge_dipole, integral_spin_inner_eq (freeState_stationary hβ)]

theorem readCharge_inv (μ : ProbabilityMeasure (SpinConfiguration 2)) (p : Charge Site) :
    readCharge μ p⁻¹ = readCharge μ p := by
  unfold readCharge
  apply integral_congr_ae
  filter_upwards with σ
  change XY.re ((p (fun x => point (σ x)))⁻¹) = _
  rw [XY.re, Circle.coe_inv_eq_conj, Complex.conj_re]
  rfl

theorem readCharge_one (μ : ProbabilityMeasure (SpinConfiguration 2)) : readCharge μ 1 = 1 := by
  simp [readCharge, XY.re]

theorem abs_readCharge_le (μ : ProbabilityMeasure (SpinConfiguration 2)) (p : Charge Site) :
    |readCharge μ p| ≤ 1 := by
  rw [readCharge, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq (by simp)
  filter_upwards with σ
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)

/-- The spins in every large enough finite region determine this reading. -/
def LocalCharge (p : Charge Site) : Prop :=
  ∀ᶠ Λ : Finset Site in atTop, ∀ z w : Site → Circle, (∀ x ∈ Λ, z x = w x) → p z = p w

theorem local_evaluation (a : Site) : LocalCharge (evaluation a) := by
  filter_upwards [eventually_ge_atTop ({a} : Finset Site)] with Λ h z w hw
  exact hw a (h (Finset.mem_singleton_self a))

theorem local_one : LocalCharge 1 := Eventually.of_forall fun _ _ _ _ => rfl

theorem LocalCharge.mul (h : LocalCharge p) (h' : LocalCharge q) : LocalCharge (p*q) := by
  filter_upwards [h,h'] with Λ hp hq z w hw
  exact congrArg₂ (· * ·) (hp z w hw) (hq z w hw)

theorem LocalCharge.div (h : LocalCharge p) (h' : LocalCharge q) : LocalCharge (p/q) := by
  filter_upwards [h,h'] with Λ hp hq z w hw
  exact congrArg₂ (· / ·) (hp z w hw) (hq z w hw)

theorem local_labels (L : List Site) : LocalCharge (labels L) := by
  induction L with
  | nil => exact local_one
  | cons a _ ih => exact (local_evaluation a).mul ih

theorem local_clusters (P N R S : List Site) : LocalCharge (clusters P N R S) :=
  ((local_labels P).div (local_labels N)).div ((local_labels R).div (local_labels S))

/-- Outside the comparison volume the arbitrary default is the origin. -/
def retract (h0 : (0 : Site) ∈ Λ) (x : Site) : ↥Λ :=
  if h : x ∈ Λ then ⟨x,h⟩ else ⟨0,h0⟩

theorem retract_val (h0 : (0 : Site) ∈ Λ) {x : Site} (hx : x ∈ Λ) :
    (retract h0 x).val = x := by
  rw [retract, dite_eq_left hx]

theorem LocalCharge.finite (hp : LocalCharge p) (hβ : 0 ≤ β) :
    ∀ᶠ Λ : Finset Site in atTop, ∀ h0 : (0 : Site) ∈ Λ,
      fourier (freeGraph hβ Λ).charge (freeGraph hβ Λ).coupling (relabel (retract h0) p) =
        readCharge (freeLaw β Λ) p := by
  filter_upwards [hp] with Λ h h0
  rw [freeGraph_fourier, ← readCharge_moment]
  apply congrArg (readCharge _)
  apply DFunLike.ext
  intro z
  exact h _ _ (fun x hx => congrArg z (retract_val h0 hx))

theorem LocalCharge.nonneg (hp : LocalCharge p) (hβ : 0 ≤ β) :
    0 ≤ readCharge (freeState β) p := by
  refine ge_of_tendsto (((continuous_readCharge p).tendsto _).comp
    (tendsto_freeLaw hβ (Ω := id) (fun S => eventually_ge_atTop S))) ?_
  filter_upwards [hp.finite hβ, eventually_ge_atTop ({0} : Finset Site)] with Λ h h0
  change 0 ≤ readCharge (freeLaw β Λ) p
  rw [← h (h0 (Finset.mem_singleton_self 0))]
  exact fourier_nonneg _ (freeGraph hβ Λ).nonneg _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm
end
