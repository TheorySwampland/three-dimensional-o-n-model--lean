module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Scale.Result

/-! Normalized complex words on arbitrary finite sets. Reversing every charge is conjugation, and cutting the slots multiplies the readings without changing their normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Word

open Filter MeasureTheory ProbabilityTheory Threshold Dipole
open StatisticalMechanics.PhaseDiagram
open XY (evaluation)
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 Normal shift)
open scoped ComplexConjugate Topology
variable {ι κ : Type} [Fintype ι] [Fintype κ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {q : ι → Label} {s : κ → Label} {x : ι → Site} {y : κ → Site} {R v : ℕ}
    {n : Normal} {d : ℤ} {C t η : ℝ}

def circle (q : ι → Label) (x : ι → Site) (σ : SpinConfiguration 2) :=
  product q x (fun z => XY.point (σ z))

def read (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (q : ι → Label) (x : ι → Site) (σ : SpinConfiguration 2) : ℂ :=
  (circle q x σ : ℂ) / (norm ν R q : ℂ)

theorem continuous_read (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (q : ι → Label) (x : ι → Site) : Continuous (read ν R q x) :=
  (continuous_subtypeVal.comp ((product q x).continuous.comp
    (continuous_pi fun z => XY.point.continuous.comp (continuous_apply z)))).div_const _

theorem kernel_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (q : ι → Label) (x : ι → Site) :
    kernel ν R q x = ∫ σ, (read ν R q x σ).re ∂ν.toMeasure := by
  simp only [read,Complex.div_ofReal_re,integral_div]
  rfl

theorem read_flip (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (q : ι → Label) (x : ι → Site) (σ : SpinConfiguration 2) :
    read ν R (Label.flip ∘ q) x σ = conj (read ν R q x σ) := by
  simp only [read,circle,product,norm,scale,Function.comp_apply,Label.atom_flip,
    Label.unit_flip,Finset.prod_inv_distrib,map_div₀,Complex.conj_ofReal]
  rw [← Circle.coe_inv_eq_conj]
  rfl

theorem read_sum (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (q : ι → Label) (s : κ → Label) (x : ι → Site) (y : κ → Site)
    (σ : SpinConfiguration 2) :
    read ν R (Sum.elim q s) (Sum.elim x y) σ = read ν R q x σ * read ν R s y σ := by
  simp only [read,circle,product,norm,scale,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,
    Complex.ofReal_mul,div_mul_div_comm]
  rfl

theorem read_cut (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (q : ι → Label) (x : ι → Site) (P : ι → Prop) [DecidablePred P] (σ : SpinConfiguration 2) :
    read ν R q x σ =
      read ν R (fun i : {i // P i} => q i) (fun i => x i) σ *
      read ν R (fun i : {i // ¬P i} => q i) (fun i => x i) σ := by
  unfold read circle product norm scale
  rw [← Fintype.prod_subtype_mul_prod_subtype P (fun i => Label.atom (x i) (q i)),
    ← Fintype.prod_subtype_mul_prod_subtype P (fun i => Label.unit _ _ (q i)),
    Complex.ofReal_mul,div_mul_div_comm]
  rfl

theorem atom_map (q : Label) (x : Site) (T : Site → Site) (z : Site → Circle) :
    Label.atom (T x) q z = Label.atom x q (z ∘ T) := by cases q <;> rfl

theorem read_map (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (q : ι → Label) (x T : ι → Site) (f : Site → Site) (σ : SpinConfiguration 2)
    (h : ∀ i, T i = f (x i)) : read ν R q T σ = read ν R q x (σ ∘ f) := by
  let ev (z : Site → Circle) : XY.Charge Site →* Circle := ⟨⟨fun p => p z,rfl⟩,fun _ _ => rfl⟩
  let z := fun w => XY.point (σ w)
  have he : circle q T σ = circle q x (σ ∘ f) := by
    change ev z (∏ i, Label.atom (T i) (q i)) = ev (z ∘ f) (∏ i, Label.atom (x i) (q i))
    rw [map_prod,map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [h]; exact atom_map _ _ _ _
  rw [read,read,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Word
end
