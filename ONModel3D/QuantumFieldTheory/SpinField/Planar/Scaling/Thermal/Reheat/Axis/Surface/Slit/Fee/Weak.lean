module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit.Fee.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Slit.Weak
import Mathlib.Tactic.Positivity

/-! Small mutual information controls all angular readings of
compactly contained windows, uniformly over the lattice placement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit

open Filter Set MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.PulseWord.Algebra
open Equator.Loop.Time
open Equator.Arm.Opening.Guard (Flat Weak spot flat_mem spot_place)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {rows : ℕ → Length.Band}
  {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index} {t : ℕ → ℝ} {A B X Y : Set ℂ} {δ : ℝ}

private theorem flat_subset_sites {s : ℝ} {ω : Circle × ℂ} {P : Finset Site}
    (hA : Sweep.Window A) (hP : Flat P) (hmem : ∀ x ∈ P, exp (-s) • spot ω x ∈ A) :
    P ⊆ Equator.Prior.flat (sites ω (magnify (exp s) A)) := by
  intro x hx
  obtain ⟨i,rfl⟩ := Equator.Plane.Bridge.place_surj (x := x) (hP x hx)
  apply flat_mem.mpr
  refine ⟨i,(mem_sites (hA.magnify (exp_pos s)).bounded).mpr ?_,rfl⟩
  refine ⟨exp (-s) • spot ω (Equator.Plane.place i),hmem _ hx,?_⟩
  change exp s • (exp (-s) • spot ω (Equator.Plane.place i)) = position ω i
  rw [spot_place,smul_smul,← exp_add,add_neg_cancel,exp_zero,one_smul]

theorem weak_uniform
    (hV : (V : Filter Light.Index) ≤ Light.mesh U) (ht : Price rows t U) (hΩ : ‖Ω‖ = 1)
    (hp : Pairs rows Ω M t V) (he : Enlargement rows Ω M t V)
    (ha : Sweep.Window A) (hb : Sweep.Window B)
    (hx : IsOpen X) (hx' : Sweep.Window X) (hy : IsOpen Y) (hy' : Sweep.Window Y)
    (hi : closure A ⊆ X) (hj : closure B ⊆ Y) (hd : Disjoint (closure X) (closure Y))
    (hδ : 0 < δ) (hcost : mutualInfo Ω (M X) (M Y) < (δ/4)^2/54) :
    ∀ᶠ i in U, ∀ ω : Circle × ℂ, ω.2 ∈ cell → ∀ P Q : Finset Site,
      Flat P → Flat Q → (∀ x ∈ P, exp (-t i) • spot ω x ∈ A) →
      (∀ y ∈ Q, exp (-t i) • spot ω y ∈ B) → Weak (XY.freeState (rows i)) P Q δ := by
  classical
  let a (i : ℕ) (ω : Circle × ℂ) := sites ω (magnify (exp (t i)) A)
  let b (i : ℕ) (ω : Circle × ℂ) := sites ω (magnify (exp (t i)) B)
  let Good (i : ℕ) (ω : Circle × ℂ) := Weak (XY.freeState (rows i)) (Equator.Prior.flat (a i ω)) (Equator.Prior.flat (b i ω)) δ
  have hsep : Disjoint A B :=
    hd.mono (subset_closure.trans (hi.trans subset_closure)) (subset_closure.trans (hj.trans subset_closure))
  have hfixed (ω : ℕ → Circle × ℂ) (hω : ∀ i, (ω i).2 ∈ cell) : ∀ᶠ i in U, Good i (ω i) := by
    have hab (i : ℕ) : Disjoint (a i (ω i)) (b i (ω i)) :=
      sites_disjoint (ha.magnify (exp_pos _)) (hb.magnify (exp_pos _))
        (Set.disjoint_image_of_injective (smul_right_injective ℂ (exp_pos _).ne') hsep) (ω i)
    apply weak rows hV (fun i => a i (ω i)) (fun i => b i (ω i)) (.of_forall hab) hδ
    exact (he.upper hp hV ht hΩ hω ha hb hx hx' hy hy' hi hj hd hcost).mono fun _ hc => hc.le
  have hselect (i : ℕ) : ∃ ω : Circle × ℂ, ω.2 ∈ cell ∧
      ((∃ θ : Circle × ℂ, θ.2 ∈ cell ∧ ¬ Good i θ) → ¬ Good i ω) := by
    by_cases hh : ∃ θ : Circle × ℂ, θ.2 ∈ cell ∧ ¬ Good i θ
    · obtain ⟨ω,hω,hn⟩ := hh
      exact ⟨ω,hω,fun _ => hn⟩
    · exact ⟨(1,0),by simp [mem_cell],fun h => (hh h).elim⟩
  choose ω hω hchosen using hselect
  filter_upwards [hfixed ω hω] with i hg
  intro θ hθ P Q hP hQ hPa hQb
  have hgood : Good i θ := by
    by_contra hn
    exact hchosen i ⟨θ,hθ,hn⟩ hg
  have hPa' := flat_subset_sites ha hP hPa
  have hQb' := flat_subset_sites hb hQ hQb
  intro f g hmf hmg hf hg hbf hbg
  exact hgood f g hmf hmg (hf.mono (Finset.coe_subset.mpr hPa'))
    (hg.mono (Finset.coe_subset.mpr hQb')) hbf hbg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit
end
