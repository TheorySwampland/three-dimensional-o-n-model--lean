module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Polarization.Word

/-! Recover words from repeated sources by polarizing each charge
separately. All sums of windows stay in the same region, including the
empty sum. Unequal lengths vanish by neutrality on both sides. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify

open Critical Collision QFTInfra.Foundation
open Collision.Split.Polarization (moment_expand)
open Local (Inside)
open List (replicate)

variable {μ η : FieldLaw 2} {D : Set (Point 2)} {T : RealTest →ₗ[ℝ] RealTest}

private theorem repeated_eq (he : Diagonal μ η D T) {f g : RealTest}
    (hf : Inside D f) (hg : Inside D g) (k : ℕ) :
    moment μ (replicate k f) (replicate k g) =
      moment η (replicate k (T f)) (replicate k (T g)) := by
  have ha : SupportedIn D ![f,g] := by
    intro i
    fin_cases i
    · exact ⟨hf.1.2,hf.1.1,hf.2⟩
    · exact ⟨hg.1.2,hg.1.1,hg.2⟩
  exact (div_left_inj₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr k.factorial_ne_zero :
    (k.factorial : ℂ) ≠ 0))).mp (he _ ha k)

private theorem unbalanced (hm : RegularLaw μ) {k l : ℕ} {f : Fin k → RealTest}
    {g : Fin l → RealTest} (hf : ∀ i, Window (f i)) (hg : ∀ i, Window (g i)) (hl : k ≠ l) :
    moment μ (List.ofFn f) (List.ofFn g) = 0 := by
  have hz := hm.stable.symmetric.neutral (List.ofFn fun i => ⟨f i,hf i⟩)
    (List.ofFn fun i => ⟨g i,hg i⟩) (by simpa only [List.length_ofFn] using hl)
  rw [table,List.map_ofFn,List.map_ofFn] at hz
  exact hz

private theorem sums_inside {k : ℕ} {f : Fin k → RealTest} (hf : ∀ i, Inside D (f i))
    (s : Finset (Fin k)) : Inside D (∑ i ∈ s, f i) :=
  Finset.sum_induction f (Inside D) (fun _ _ => Inside.add) (Inside.zero D) (fun i _ => hf i)

private theorem ofFn_eq (he : Diagonal μ η D T) (hm : RegularLaw μ) (hn : RegularLaw η)
    (hT : ∀ {f : RealTest}, Inside D f → Window (T f)) {k l : ℕ}
    (f : Fin k → RealTest) (g : Fin l → RealTest)
    (hf : ∀ i, Inside D (f i)) (hg : ∀ i, Inside D (g i)) :
    moment μ (List.ofFn f) (List.ofFn g) =
      moment η (List.ofFn (T ∘ f)) (List.ofFn (T ∘ g)) := by
  by_cases hl : k = l
  · subst l
    rw [moment_expand hm.products, moment_expand hn.products]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [repeated_eq he (sums_inside hf sᶜ) (sums_inside hg tᶜ),map_sum,map_sum]
    rfl
  exact (unbalanced hm (fun i => (hf i).1) (fun i => (hg i).1) hl).trans
    (unbalanced hn (fun i => hT (hf i)) (fun i => hT (hg i)) hl).symm

theorem Diagonal.words (he : Diagonal μ η D T) (hm : RegularLaw μ) (hn : RegularLaw η)
    (hT : ∀ {f : RealTest}, Inside D f → Window (T f)) : Words μ η D T := by
  intro P N hP hN
  rw [← List.ofFn_get P, ← List.ofFn_get N, List.map_ofFn, List.map_ofFn]
  exact ofFn_eq he hm hn hT P.get N.get (fun i => hP _ (P.get_mem i)) (fun i => hN _ (N.get_mem i))

theorem Agrees.moments (he : Agrees μ η Set.univ) (hm : RegularLaw μ) (hn : RegularLaw η)
    (P N : List RealTest) (hP : Windows P) (hN : Windows N) :
    moment μ P N = moment η P N := by
  have hd : Diagonal μ η Set.univ LinearMap.id := he
  have hw := hd.words hm hn (fun hf => hf.1) P N
    (fun f hf => ⟨hP f hf, Set.subset_univ _⟩) (fun g hg => ⟨hN g hg, Set.subset_univ _⟩)
  change moment μ P N = moment η (P.map id) (N.map id) at hw
  rwa [List.map_id,List.map_id] at hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify
