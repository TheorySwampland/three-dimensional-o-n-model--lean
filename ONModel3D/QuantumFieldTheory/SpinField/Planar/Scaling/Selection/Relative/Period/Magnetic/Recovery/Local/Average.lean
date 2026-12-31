module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Multiply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Integral


/-! Weak integration of a multilinear array commutes with jet
multiplication and with a varying test jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local

open MeasureTheory Network Module
open UniqueCFT.Rigidity.Arc (Jet)
open scoped Classical

variable {Γ Ω X : Type} [MeasurableSpace Γ] [MeasurableSpace Ω]
    {μ : Measure Ω} {n k : ℕ}

structure Average (μ : Measure Ω) (v : N Γ) (f : Ω → N Γ) : Prop where
  integrable : ∀ t : Table.Map Γ, Integrable (fun y => N.eval Γ (f y) t) μ
  eval : ∀ t : Table.Map Γ, N.eval Γ v t = ∫ y, N.eval Γ (f y) t ∂μ

theorem Dominated.average {f : Ω → N Γ} {w : Ω → ℝ} (h : Dominated μ f w) :
    Average μ h.integral f := ⟨h.integrable,h.eval⟩

theorem Average.smul {v : N Γ} {f : Ω → N Γ} (h : Average μ v f) (c : ℝ) :
    Average μ (c • v) (fun y => c • f y) := by
  constructor
  · intro t
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    exact (h.integrable t).const_mul c
  intro t
  simp only [map_smul,_root_.smul_apply,smul_eq_mul,integral_const_mul,h.eval]

theorem Average.sum {ι : Type} (s : Finset ι) {v : ι → N Γ} {f : ι → Ω → N Γ}
    (h : ∀ i ∈ s, Average μ (v i) (f i)) :
    Average μ (∑ i ∈ s, v i) (fun y => ∑ i ∈ s, f i y) := by
  constructor
  · intro t
    simp only [map_sum,_root_.sum_apply]
    exact integrable_finsetSum _ fun i hi => (h i hi).integrable t
  intro t
  simp only [map_sum,_root_.sum_apply]
  rw [integral_finsetSum _ fun i hi => (h i hi).integrable t]
  exact Finset.sum_congr rfl fun i hi => (h i hi).eval t

theorem Average.multiply {V : (Fin k → X) → N Γ} {f : Ω → (Fin k → X) → N Γ}
    (h : ∀ x, Average μ (V x) (fun y => f y x)) (U : Fin k → Values n X) (i : Index n) :
    Average μ (Local.multiply n V U i) (fun y => Local.multiply n (f y) U i) :=
  Average.sum Finset.univ fun σ _ => (h (fun j => U j (σ j))).smul (component i (factor σ))

theorem Average.read {v : Values n (N Γ)} {f : Ω → Values n (N Γ)}
    (h : ∀ i, Average μ (v i) (fun y => f y i)) (t : Values n (Table.Map Γ))
    (L : Dual ℝ (Jet ℂ n)) :
    Integrable (fun y => L (Local.read (f y) t)) μ ∧
      L (Local.read v t) = ∫ y, L (Local.read (f y) t) ∂μ := by
  have hi (j i : Index n) := ((h i).integrable (t j)).mul_const (L (basis n j * basis n i))
  simp only [read_eq,map_sum,map_smul,smul_eq_mul]
  refine ⟨integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hi j i,?_⟩
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hi j i]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun i _ => hi j i]
  exact Finset.sum_congr rfl fun i _ => by rw [(h i).eval,integral_mul_const]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local
end
