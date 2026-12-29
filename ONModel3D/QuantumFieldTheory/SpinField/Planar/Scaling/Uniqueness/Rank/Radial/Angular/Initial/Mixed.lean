module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Mixed.Definition

/-! Returning a split pair and its complement to the original order
preserves the radial vector as well as every charge monomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

open Thermal.Dose.Neutral.Fourier (Label Cut)

variable {K : Kernel 2} {Δ : ℝ} {m n : ℕ}

private def trailing (k : ℕ) (e : Fin m ≃ Fin n) : Fin (k + m) ≃ Fin (k + n) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _) e).trans finSumFinEquiv)

private theorem trailing_append {k : ℕ} {α : Type} (e : Fin m ≃ Fin n)
    (x : Fin k → α) (y : Fin n → α) :
    Fin.append x y ∘ trailing k e = Fin.append x (y ∘ e) := by
  funext i
  cases i using Fin.addCases <;> simp [trailing]

theorem state_reindex (g : Geometry K Δ) (l : Fin n → Fin 2)
    {z : Config 2 n} (hz : Good z) (e : Fin m ≃ Fin n) :
    state (magneticExtension K) Δ (l ∘ e) (z ∘ e) = state (magneticExtension K) Δ l z := by
  have he : Good (z ∘ e) :=
    ⟨hz.1.comp e.injective,fun _ => hz.2.1 _,fun _ => hz.2.2 _⟩
  rw [state,dite_eq_left he,state,dite_eq_left hz]
  apply inner_vector_ext
  intro w
  rw [real_inner_comm,real_inner_comm (vector _ _ w) (vector _ _ (hz.word l)),inner_vector g.conformal,
    inner_vector g.conformal,pairing,pairing]
  have h := reindex g.conformal (Fin.append w.label l)
    (w.joint_distinct (hz.word l)) (trailing w.length e)
  change spin _ _ _ (Fin.append w.outer z ∘ trailing w.length e) =
    spin _ _ _ (Fin.append w.outer z) at h
  rw [trailing_append,trailing_append] at h
  exact congrArg ((w.scale Δ)⁻¹ * ·) h

theorem cosine_reindex (g : Geometry K Δ) (q : Fin n → Bool)
    {z : Config 2 n} (hz : Good z) (e : Fin m ≃ Fin n) :
    cosine K Δ (z ∘ e) (q ∘ e) = cosine K Δ z q := by
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl (Fin 2))) _ _ fun l => ?_
  change (product q l).re • state (magneticExtension K) Δ l z =
    (product (q ∘ e) (l ∘ e)).re • state (magneticExtension K) Δ (l ∘ e) (z ∘ e)
  rw [state_reindex g l hz e]
  exact congrArg (fun v : ℂ => v.re • _) (e.prod_comp (fun i => leg (q i) (l i))).symm

variable {b : Label (m+1)} (c : Cut b)

private def order : Fin (2+2*(m+1)) ≃ Fin (2*(m+1)+2) :=
  Equiv.ofBijective (Fin.append ![c.left,c.left.succAbove c.right] c.skip) (by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,by simp [Nat.add_comm]⟩
    intro i
    by_cases h : i = c.left
    · exact ⟨Fin.castAdd _ 0,by rw [Fin.append_left]; exact h.symm⟩
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
    by_cases h' : j = c.right
    · exact ⟨Fin.castAdd _ 1,by rw [Fin.append_left,h']; rfl⟩
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h'
    exact ⟨Fin.natAdd 2 k,by rw [Fin.append_right]; rfl⟩)

private theorem split_append {α : Type} (f : Fin (2*(m+1)+2) → α) :
    f ∘ order c = Fin.append ![f c.left,f (c.left.succAbove c.right)] (f ∘ c.skip) := by
  funext i
  change f (Fin.append ![c.left,c.left.succAbove c.right] c.skip i) = _
  cases i using Fin.addCases with
  | left i =>
    rw [Fin.append_left,Fin.append_left]
    fin_cases i <;> rfl
  | right i => rw [Fin.append_right,Fin.append_right]; rfl

theorem split_good : Good (Fin.append c.pair.p c.rest.p) := by
  have he : b.p ∘ order c = Fin.append c.pair.p c.rest.p := split_append c b.p
  rw [← he]
  exact ⟨b.good.1.comp (order c).injective,fun _ => b.good.2.1 _,fun _ => b.good.2.2 _⟩

theorem mixed (g : Geometry K Δ) {b : Label (m+1)} (c : Cut b) :
    join K Δ c.pair.q c.rest.q c.pair.p c.rest.p = c.mixed K Δ := by
  have hx : b.p ∘ order c = Fin.append c.pair.p c.rest.p := split_append c b.p
  have hq : b.q ∘ order c = Fin.append c.pair.q c.rest.q := by
    rw [split_append,c.plus,c.minus]
    rfl
  have ho : c.other.q ∘ order c = Fin.append (fun i => !(c.pair.q i)) c.rest.q := by
    rw [split_append]
    have h : c.other.q ∘ c.skip = c.rest.q := by
      funext j
      simp [Cut.skip,Cut.other]
    rw [h]
    simp only [Cut.other,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    refine congrArg (fun q : Fin 2 → Bool => Fin.append q c.rest.q) ?_
    funext i
    fin_cases i <;> rfl
  rw [join,c.mixed_eq,← hx,← hq,← ho,cosine_reindex g b.q b.good]
  exact congrArg (fun v => (1/2:ℝ) • (b.read K Δ + v)) (cosine_reindex g c.other.q b.good _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial
end
