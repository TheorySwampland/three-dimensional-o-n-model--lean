module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Chart
public import ONModel3D.StatisticalMechanics.ExternalField.Kernel.Free
import Mathlib.Tactic.Ring

/-! The free law of a finite region in a homogeneous field as a finite graph. The
transport of a source holds in every region for smooth local functions of the
environment, continuity/scalar-variance/transport.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Function MeasureTheory
open LeeYang (mean)
open Mark (Axes vectors reading spinAction)
open ExternalField (freeLaw)
open scoped InnerProductSpace

variable {N : ℕ+} {β h : ℝ} {e : Spin N} {E : Axes N} {Λ S Q : Finset Site} {x y : Site}
  {G : SpinConfiguration N → ℝ} {D : Site → SpinConfiguration N → ℝ}

/-- The free law as the Gibbs mean of the graph of the region. -/
theorem integral_free (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site)
    {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
    ∫ σ, F σ ∂(freeLaw β e h Λ).toMeasure =
      mean (spinAction (inner β Λ) fun _ => h • e.val) fun η =>
        F (fillRegion Λ (fun _ => e) η) := by
  have h1 := ExternalField.integral_freeLaw β e h Λ ⟨F, hF⟩
  have h2 : boundary β e h Λ 0 = fun _ => h • e.val := by
    funext i
    simp [boundary]
  refine h1.trans ((fieldExpectation_eq β e h Λ 0 _).trans ?_)
  rw [h2]
  rfl

theorem along_field (e : Spin N) (h : ℝ) (p : SpinSpace N) (i : ↥Λ) :
    Mark.along p (fun _ : ↥Λ => h • e.val) i = h * ⟪e.val, p⟫_ℝ := by
  rw [Mark.along, real_inner_smul_right, real_inner_comm]

/-- The covered filling of a region. -/
theorem cover_fill (E : Axes N) (e : Spin N) (η : Pattern N Λ) :
    cover E (fillRegion Λ (fun _ => e) η) = fillRegion Λ (fun _ => E.fold e) (folds E η) := by
  funext x
  by_cases hx : x ∈ Λ <;> simp [cover, fillRegion, hx, folds]

theorem fill_update (τ : SpinConfiguration N) (η : Pattern N Λ) (i : ↥Λ) (w : Spin N) :
    fillRegion Λ τ (update η i w) = update (fillRegion Λ τ η) i.val w := by
  funext x
  by_cases hx : x ∈ Λ
  · by_cases hi : x = i.val
    · subst hi
      simp [fillRegion]
    · have hn : (⟨x, hx⟩ : ↥Λ) ≠ i := fun he => hi (congrArg Subtype.val he)
      simp [fillRegion, hx, hi, hn]
  · have hi : x ≠ i.val := fun he => hx (he ▸ i.property)
    simp [fillRegion, hx, hi]

/-- A smooth local function of the environment on the graph of a region. -/
theorem IsSmooth.graph (hG : IsSmooth E S G D) (e : Spin N) : IsSmoothGraph (V := ↥Λ) E
    (fun η => G (fillRegion Λ (fun _ => E.fold e) η))
      (fun i η => D i.val (fillRegion Λ (fun _ => E.fold e) η)) := by
  have hm (η : Pattern N Λ) (hη : η ∈ foldedSet ↥Λ E) :
      fillRegion Λ (fun _ => E.fold e) η ∈ covered E := fun x => by
    by_cases hx : x ∈ Λ
    · simpa [fillRegion, hx] using hη ⟨x, hx⟩
    · simp only [fillRegion, dite_eq_right hx]
      exact ⟨(abs_nonneg _).trans_eq (p_fold E e).symm, (abs_nonneg _).trans_eq (q_fold E e).symm⟩
  have hc := (continuous_fill (N := N) Λ fun _ => E.fold e).continuousOn (s := foldedSet ↥Λ E)
  refine ⟨hG.continuous.comp hc hm, fun i => (hG.continuous_deriv i.val).comp hc hm,
    fun i η hη hp hq => ?_⟩
  have hi : fillRegion Λ (fun _ => E.fold e) η i.val = η i := dite_eq_left i.property
  have h1 := hG.deriv i.val _ (hm η hη) (by rwa [hi]) (by rwa [hi])
  simp only [swirlAt, hi] at h1
  simpa only [fill_update] using h1

/-- The marked reading of a source in a region with free boundary. -/
def freeReading (β s : ℝ) (Λ : Finset Site) (d : Site → ℝ) (a : Site → ℝ) (i : ↥Λ) : ℝ :=
  reading (inner β Λ) (fun _ => s) (within Λ d) (within Λ a) i

/-- The transport of a source in a region with free boundary. -/
theorem free_transport (hh : 0 < h * ⟪e.val, E.p⟫_ℝ) (heq : ⟪e.val, E.p⟫_ℝ = ⟪e.val, E.q⟫_ℝ)
    (hG : IsSmooth E S G D) (d : Site → ℝ) :
    ∫ σ, G (cover E σ) * ∑ y ∈ Λ, d y * ⟪E.q - E.p, (σ y).val⟫_ℝ ∂(freeLaw β e h Λ).toMeasure =
      ∫ σ, ∑ i : ↥Λ, freeReading β (h * ⟪e.val, E.p⟫_ℝ) Λ d (amplitude E.p σ) i *
        freeReading β (h * ⟪e.val, E.p⟫_ℝ) Λ (fun _ => h * ⟪e.val, E.p⟫_ℝ) (amplitude E.q σ) i *
          D i.val (cover E σ) ∂(freeLaw β e h Λ).toMeasure := by
  let s := h * ⟪e.val, E.p⟫_ℝ
  have hs (x : Site) : Continuous fun σ : SpinConfiguration N => (σ x).val :=
    continuous_subtypeVal.comp (continuous_apply x)
  have hsum : Continuous fun σ : SpinConfiguration N => ∑ y ∈ Λ, d y * ⟪E.q - E.p, (σ y).val⟫_ℝ :=
    continuous_finsetSum _ fun y _ => continuous_const.mul (continuous_const.inner (𝕜 := ℝ) (hs y))
  have hleft : Continuous fun σ : SpinConfiguration N =>
      G (cover E σ) * ∑ y ∈ Λ, d y * ⟪E.q - E.p, (σ y).val⟫_ℝ :=
    (continuous_comp_cover hG.continuous).mul hsum
  have hread (d : Site → ℝ) (p : SpinSpace N) (i : ↥Λ) : Continuous
      fun σ : SpinConfiguration N => freeReading β s Λ d (amplitude p σ) i :=
    (Mark.continuous_reading i).comp (continuous_pi fun j =>
      (continuous_apply j.val).comp (continuous_amplitude p))
  have hright : Continuous fun σ : SpinConfiguration N => ∑ i : ↥Λ,
      freeReading β s Λ d (amplitude E.p σ) i *
        freeReading β s Λ (fun _ => s) (amplitude E.q σ) i * D i.val (cover E σ) :=
    continuous_finsetSum _ fun i _ => ((hread d E.p i).mul (hread _ E.q i)).mul
      (continuous_comp_cover (hG.continuous_deriv i.val))
  have hH (i : ↥Λ) : Mark.along E.p (fun _ : ↥Λ => h • e.val) i = s ∧
      Mark.along E.q (fun _ : ↥Λ => h • e.val) i = s :=
    ⟨along_field e h E.p i, (along_field e h E.q i).trans (congrArg (h * ·) heq.symm)⟩
  have hid := mean_transport (inner_symm β Λ) hh hH (hG.graph e) (within Λ d)
  rw [integral_free β e h Λ hleft, integral_free β e h Λ hright]
  have hp : Mark.along E.p (fun _ : ↥Λ => h • e.val) = fun _ => s := funext fun i => (hH i).1
  have hq : Mark.along E.q (fun _ : ↥Λ => h • e.val) = fun _ => s := funext fun i => (hH i).2
  rw [hp, hq] at hid
  have hin (η : Pattern N Λ) (i : ↥Λ) : fillRegion Λ (fun _ => e) η i.val = η i :=
    dite_eq_left i.property
  have ha (p : SpinSpace N) (η : Pattern N Λ) : within Λ (amplitude p (fillRegion Λ (fun _ => e) η)) =
      fun j => |Mark.along p (vectors η) j| := funext fun j => by
    rw [within, amplitude, hin]
    rfl
  refine Eq.trans (congrArg _ (funext fun η => ?_)) (hid.trans (congrArg _ (funext fun η => ?_)))
  · rw [cover_fill, ← Finset.sum_coe_sort Λ]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [hin]; rfl)
  · simp only [freeReading, cover_fill, ha]
    rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
