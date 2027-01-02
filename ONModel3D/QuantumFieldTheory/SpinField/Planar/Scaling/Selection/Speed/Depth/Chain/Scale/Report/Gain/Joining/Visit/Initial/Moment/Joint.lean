module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Moment.Coordinate

/-! Replace the finitely many polynomial inputs one at a time by the physical reader. Each remaining factor has all the moments needed for the next replacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving

open MeasureTheory Network Network.Flow Finset Critical
open Flow.Slot (Local Mass)
open Reference (Reader)
open Stress.Shear.Net.Law (memLp_product memLp_power)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Network.Flow.Frame κ} {u q d : ℝ}
    {η : Wide} {g : Layout F u q} {μ : FieldLaw 2}
    {Y : A → Mass F u} {T : Reader A} {Z : Field 2 → ℝ}

open Function
variable {n : ℕ} {v : Fin n → Field 2 → Field 2}
    {f : (Fin n → Mass F u) → ℝ}

private theorem extract (i : Fin n) (x : Fin n → Field 2 → ℝ)
    (z Z : Field 2 → ℝ) (μ : FieldLaw 2) :
    (∫ ω, (∏ j, Function.update x i z j ω) * Z ω ∂μ.toMeasure) =
      ∫ ω, z ω * ((∏ j ∈ univ.erase i, x j ω) * Z ω) ∂μ.toMeasure := by
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [← mul_prod_erase _ _ (mem_univ i),update_self,mul_assoc]
  exact congrArg (fun r => z ω * (r * Z ω)) (prod_congr rfl fun j hj => by
    rw [update_of_ne (mem_erase.mp hj).1])

theorem joint (hw : Admissible F η d) (hr : Realized g η d Y T μ)
    (hm : Bounded q μ) (a : Fin n → A)
    (hv : ∀ i, MeasurePreserving (v i) μ.toMeasure μ.toMeasure)
    (hf : Separate f) (hZ : Moments μ Z)
    (hp : ∀ p : Fin n → Polynomial q, f (fun i => (p i).mass g hw) =
      ∫ ω, (∏ i, (p i).value (v i ω)) * Z ω ∂μ.toMeasure) :
    f (fun i => Y (a i)) =
      ∫ ω, (∏ i, (T.law (v i ω)).mass (a i)) * Z ω ∂μ.toMeasure := by
  let law := fun i ω => (T.law (v i ω)).mass (a i)
  have aux (s : Finset (Fin n)) (y : Fin n → Mass F u) (x : Fin n → Field 2 → ℝ)
      (h : ∀ i, if i ∈ s then y i = Y (a i) ∧ x i = law i
        else ∃ p : Polynomial q, y i = p.mass g hw ∧ x i = (fun ω => p.value (v i ω))) :
      f y = ∫ ω, (∏ i, x i ω) * Z ω ∂μ.toMeasure := by
    induction s using Finset.induction_on generalizing y x with
    | empty =>
      simp only [notMem_empty,ite_false] at h
      choose p hy hx using h
      rw [funext hy,funext hx]
      exact hp p
    | @insert i s hi ih =>
      have hM (j) : Moments μ (x j) := by
        specialize h j
        split_ifs at h
        · rw [h.2]
          exact (reader_moments μ T _).view (hv j)
        obtain ⟨p,_,h'⟩ := h
        rw [h']
        exact (moment_of_poly hm p).view (hv j)
      have hi' := h i
      rw [ite_eq_left (mem_insert_self ..)] at hi'
      have he := coordinate_view hw hr hm (a i) (hv i) (hf y i)
        ((Moments.prod (univ.erase i) hM).mul hZ).square
      have hz (p : Polynomial q) : f (Function.update y i (p.mass g hw)) =
          ∫ ω, p.value (v i ω) * ((∏ j ∈ univ.erase i, x j ω) * Z ω) ∂μ.toMeasure := by
        rw [← extract i x (fun ω => p.value (v i ω)) Z μ]
        refine ih _ _ (fun j => ?_)
        by_cases hj : j = i
        · subst j
          rw [ite_eq_right hi,update_self,update_self]
          exact ⟨p,rfl,rfl⟩
        rw [update_of_ne hj,update_of_ne hj]
        simpa only [mem_insert,hj,false_or] using h j
      have h₁ := he hz
      rw [← hi'.1,update_eq_self] at h₁
      have h₂ := extract i x (x i) Z μ
      rw [update_eq_self,hi'.2] at h₂
      exact h₁.trans h₂.symm
  exact aux univ _ law (fun i => by rw [ite_eq_left (mem_univ i)]; exact ⟨rfl,rfl⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving
end
