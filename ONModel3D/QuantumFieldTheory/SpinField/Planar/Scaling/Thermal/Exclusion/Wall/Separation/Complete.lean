module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Circuit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Approximation

/-! Read the whole face record using all strongly magnetic
bounded angular representatives as coordinates. Individual strong
approximation implies simultaneous approximation of each finite
continuous decision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {I : Type*} {g : Sheet h l j t I} {B D L : ι → Set Site}
  {ρ η ζ : ι → Measure Spin} {X Y m n : ι → Reading} {a b : ℝ}
  {H J K : ι → Set Site}

def Sheet.bounded (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ) (t : ℝ)
    (hS : IsRawField S) (X : I → ι → Reading) (hx : ∀ k i, Valid (X k i))
    (hs : ∀ k, Strong h l j t (fun _ => Set.univ) (X k)) : Sheet h l j t I where
  data i σ k := X k i σ
  measurable _ i := Measurable.of_eval fun k => (hx k i).1
  magnetic F ε hε := by
    obtain ⟨δ,hd,he⟩ := circuit_accuracy F hε
    choose G hg using fun k : Fin F.count => hs (F.label k) _ hd
    refine ⟨circuit F G,?_⟩
    filter_upwards [eventually_all.mpr hg] with i hi
    have ht : (circuit F G).lattice h (j i) =
        fun σ => F.score (fun k => (G k).lattice h (j i) σ) :=
      funext fun σ => read_circuit F G (Annulus.read t (Window.normalized h (j i) σ))
    rw [ht]
    exact he (fun k => X (F.label k) i) (fun k => (G k).lattice h (j i))
      (fun k => hx _ i) (fun k => lattice_valid h hS _ _) (fun k => (hi k).2)

structure Channel (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ) (t : ℝ)
    (L : ι → Set Site) where
  read : ι → Reading
  valid : ∀ i, Valid (read i)
  support : ∀ᶠ i in l, DependsOn (read i) (L i)
  magnetic : Strong h l j t (fun _ => Set.univ) read

def complete (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ) (t : ℝ)
    (hS : IsRawField S) (L : ι → Set Site) : Sheet h l j t (Channel h l j t L) :=
  Sheet.bounded h l j t hS Channel.read Channel.valid Channel.magnetic

theorem complete_on (hS : IsRawField S) : (complete h l j t hS L).On L :=
  fun k => k.support

theorem Channel.approx (k : Channel h l j t L) (hS : IsRawField S) :
    MagneticFactor h l j (complete h l j t hS L) k.read := by
  intro ε hε
  let F : Decision (Channel h l j t L) :=
    ⟨1,fun _ => k,⟨fun z => max 0 (min 1 (z 0)),by fun_prop⟩,
      fun _ => ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩⟩
  refine ⟨F,.of_forall fun i => ?_⟩
  have he : (complete h l j t hS L).score F i = k.read i := by
    funext σ
    change max 0 (min 1 (k.read i σ)) = k.read i σ
    rw [min_eq_right ((k.valid i).2 σ).2,max_eq_right ((k.valid i).2 σ).1]
  rw [he]
  simpa [loss] using hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
