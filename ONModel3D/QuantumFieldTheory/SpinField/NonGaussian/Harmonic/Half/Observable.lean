module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cartesian.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Word.Part

/-! Factor each finite real reading before taking the reflected square. Locality holds for all sites, including repeated insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half

open MeasureTheory
variable {k l : ℕ}

def observable (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) (q : Fin k → Label)
    (b : Fin k → Fin 2) (x : Fin k → Site) (σ : SpinConfiguration 2) :=
  ∏ i, Cartesian.part (b i) (Cartesian.amplitude ν R (q i) (x i) σ)

theorem coord (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (q : Label) (x : Site) (σ : SpinConfiguration 2) :
    Cartesian.amplitude ν R q x σ = Word.read ν R (fun _ : Fin 1 => q) (fun _ => x) σ := by
  rw [Cartesian.read_prod,Fin.prod_univ_one]

theorem observable_cont (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (q : Fin k → Label) (b : Fin k → Fin 2) (x : Fin k → Site) :
    Continuous (observable ν R q b x) := by
  refine continuous_finsetProd _ fun i _ => ?_
  simp only [Cartesian.part,coord]
  split
  · exact Complex.continuous_re.comp (Word.continuous_read ..)
  exact Complex.continuous_im.comp (Word.continuous_read ..)

theorem observable_local (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (q : Fin k → Label) (b : Fin k → Fin 2) (x : Fin k → Site)
    {S : Set Site} (hx : ∀ i, x i ∈ S) :
    DependsOn (observable ν R q b x) S := by
  intro σ τ he
  unfold observable
  refine Finset.prod_congr rfl fun i _ => ?_
  have ht : Set.EqOn σ τ (Set.range (fun _ : Fin 1 => x i)) := by
    rintro _ ⟨_,rfl⟩
    exact he _ (hx i)
  have hh (c : Bool) := (Word.local_part ν R (fun _ : Fin 1 => q i)
    (fun _ => x i) c).dependsOn ht
  simp only [Cartesian.part,coord]
  split
  · exact hh true
  exact hh false

theorem observable_map (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (q : Fin k → Label) (b : Fin k → Fin 2) (x : Fin k → Site) (T : Site → Site)
    (σ : SpinConfiguration 2) :
    observable ν R q b (T ∘ x) σ = observable ν R q b x (σ ∘ T) := by
  unfold observable
  exact Finset.prod_congr rfl fun i _ => by
    rw [coord,coord,Word.read_map ν R _ (fun _ => x i) (fun _ => (T ∘ x) i) T σ (fun _ => rfl)]

theorem append (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (q : Fin k → Label) (b : Fin k → Fin 2) (x : Fin k → Site)
    (s : Fin l → Label) (d : Fin l → Fin 2) (y : Fin l → Site) (σ : SpinConfiguration 2) :
    observable ν R (Fin.append q s) (Fin.append b d) (Fin.append x y) σ =
      observable ν R q b x σ * observable ν R s d y σ := by
  simp only [observable,Fin.prod_univ_add,Fin.append_left,Fin.append_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half
end
