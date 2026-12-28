module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Annulus.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Plan

/-! Conditional endpoint estimates for arbitrary crops on one fixed frame and phase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Annulus

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open NonGaussian Mesh
open Mesh.Root (Nets)
open Height.Distance (Profile)
open scoped Classical



/-- Total variation bound at a fixed mesh and clipping scale. -/
def Estimate (N : Nets) (b : Bool) (ν : Grid.Law) (W : Grid.Window) (M E : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (r : ℕ) (w : Nets.Sample)
    (j : I → Nets.Label) (T : Finset I)
    (S : Profile → I × Fin 2 → Observable) (c : Site) (R : ℝ),
    M * N.length b / 131072 ≤ R → R ≤ 4*M*N.length b →
    Mesh.Root.Block.Layout N W ν r w b j T S c R →
    ∀ A B : Finset Site, (∀ x ∈ A, ‖x-c‖ ≤ 3*R) → (∀ x ∈ B, 40*R < ‖x-c‖) →
    (∫ η, Height.Endpoint.tv ν (S (Height.level N.k N.D η)) A B ∂Height.law.toMeasure) ≤ E

structure Budget (f : Height.Label → ℝ) (E : ℝ) : Prop where
  nonneg : ∀ η, 0 ≤ f η
  integrable : Integrable f Height.law.toMeasure
  mean : (∫ η, f η ∂Height.law.toMeasure) ≤ E

variable {I : Type} [Fintype I] {N : Nets} {b : Bool} {w : Nets.Sample}
    {n : ℕ} {p : Point 2} {ν : Grid.Law} {W : Grid.Window}
    {h M v L E F : ℝ} {f g : Height.Label → ℝ}

theorem Budget.zero (hE : 0 ≤ E) : Budget (fun _ => 0) E :=
  ⟨fun _ => le_rfl, integrable_zero _ _ _, by simpa only [integral_zero]⟩

theorem Budget.mono (hf : Budget f E) (he : E ≤ F) : Budget f F :=
  ⟨hf.nonneg, hf.integrable, hf.mean.trans he⟩

theorem Budget.add (hf : Budget f E) (hg : Budget g F) :
    Budget (fun η => f η + g η) (E+F) := by
  refine ⟨fun η => add_nonneg (hf.nonneg η) (hg.nonneg η), hf.integrable.add hg.integrable, ?_⟩
  rw [integral_add hf.integrable hg.integrable]
  exact add_le_add hf.mean hg.mean

theorem Budget.sum {f : I → Height.Label → ℝ} (hf : ∀ i, Budget (f i) E) :
    Budget (fun η => ∑ i, f i η) (Fintype.card I * E) := by
  refine ⟨fun η => Finset.sum_nonneg fun i _ => (hf i).nonneg η,
    integrable_finsetSum _ fun i _ => (hf i).integrable, ?_⟩
  rw [integral_finsetSum _ fun i _ => (hf i).integrable]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => (hf i).mean)

theorem Budget.term {f : I → Height.Label → ℝ} (hf : ∀ i, Budget (f i) E)
    (η : Height.Label) (j : I) : f j η ≤ ∑ i, f i η :=
  Finset.single_le_sum (f := fun i => f i η) (fun i _ => (hf i).nonneg η) (Finset.mem_univ j)

theorem Estimate.endpoint (he : Estimate N b ν W M E)
    (hc : N.Comparable) (hn : 0 < n) (hℓ : N.length b = n*h)
    (z : Spacing → Spacing) (c : ℝ) (x y : Point 2)
    (ht : ∀ j, Measurable ((Root.markedTable N b w W ν z n h L c x y).signal j))
    (hs : Support.Inside (Root.markedTable N b w W ν z n h L c x y) (mesh n) h)
    (hv : 8*h ≤ v) (hu : h*M/65536 ≤ v) (hv' : v ≤ h*M)
    {e : I ↪ Index N L} (hcore : Core N b w e n p v) {J : Type} [Fintype J]
    (T : Grid.Table J) :
    Budget (fun η => Height.Endpoint.tv ν (fun j : I × Fin 2 =>
      (Root.markedTable N b (Nets.replaceHeight b w η) W ν z n h L c x y).signal
        (e j.1,j.2)) (Support.inner (mesh n) p v) (Support.exterior T (mesh n) h p v)) E := by
  obtain ⟨r,hr,hr'⟩ := room_exists N b w L (center n p) (width n v)
  have hl := layout hn hℓ hc (hcore.complete hn hℓ hv) hr' ht hs W ν
  have ha := (wide hℓ hv).1
  obtain ⟨h₁,h₂⟩ := width_range hℓ hu hv'
  let A := Support.inner (mesh n) p v
  let B := Support.exterior T (mesh n) h p v
  have htv := he r w _ _ _ _ _ h₁ h₂ hl A B (inner_le hn ha) (exterior_gt hn ha T)
  have hme := (Height.Variation.tv_test ν hl.measurable A B).comp
    (show Measurable (Height.level N.k N.D) from
      Measurable.of_eval (Height.measurable_level N.k N.D))
  have hi := hme.integrable Height.law.toMeasure
  have eq := hr.sheet_eq W ν z n h c x y e
  dsimp only at eq
  simp only [Function.comp_def, eq] at hi
  simp only [eq] at htv
  exact ⟨fun _ => Height.Endpoint.tv_nonneg .., hi, htv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Annulus
end
